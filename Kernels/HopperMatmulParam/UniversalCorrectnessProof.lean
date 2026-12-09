import Kernels.HopperMatmulParam.OutputMatrixValueProof
import Kernels.HopperMatmulParam.OutputCoverageProof
import Common.Proof.Relations.ReadIntervalRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Original matrix Post for every complete candidate satisfying the
unchanged unified public model. No expected Oracle, untaintedness, noMixed
or scheduling assumption is supplied by the caller. -/
theorem universal_correctness
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) : Post p a b e.observe := by
  obtain ⟨admitted,w,constraints⟩:=consistent
  obtain ⟨producerSnapshot,_⟩:=complete_raw_execution p initial profile a b pre (coord p 0)
    (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)) (complete (coord p 0))
  obtain ⟨copies⟩:=graph_source_copy_inventory p profile initial a b pre e w constraints complete producerSnapshot
  have laws:=candidate_memory_laws_of_pre p profile initial a b pre e complete w constraints
  intro byte
  have layout:=pre_buffer_byte_layout p initial a b pre .c byte.val byte.isLt
  have allocated:=e.observe_allocated p.launch.device (p.c+BitVec.ofNat 64 byte.val) ⟨2,byte.val⟩ layout
  rw [allocated]
  have covered:=e.domain.covers p.launch.device (p.c+BitVec.ofNat 64 byte.val) ⟨2,byte.val⟩ layout
  obtain ⟨site,siteMember,siteEq⟩:=List.mem_map.mp covered
  let readEvent:=observerEvent (geometry p).launch site (e.observed site.physical)
  have readMember : readEvent∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,ObservedExecution.observerEvents]
    exact Or.inr (List.mem_map.mpr ⟨site,siteMember,rfl⟩)
  obtain ⟨read,readHere⟩:=List.mem_iff_getElem?.mp readMember
  have graphRead : (w.graph e).event? read=some readEvent:=readHere
  obtain ⟨readOp,readAccess,readMemory,readSelected,readPhysical⟩:=e.observer_reads_site site siteMember
  have readFound : (w.graph e).memory? read=some readOp := by
    simp only [ExecutionGraph.memory?,graphRead,Option.bind_some]
    exact readMemory
  have reading : (w.graph e).toByteGraph.reads read site.physical (e.observed site.physical):=
    ⟨readOp,readFound,readAccess,readSelected,readPhysical⟩
  have allocation : site.physical.allocation=2 := by rw [siteEq]
  have untainted:=output_observer_untainted p profile initial a b pre e w constraints complete
    read site siteMember graphRead allocation
  obtain ⟨write,value,written⟩:=graph_output_byte_has_write p profile initial a b pre e w complete byte
  obtain ⟨tag⟩:=graph_tagged_output_write p profile initial a b pre e w complete write ⟨2,byte.val⟩
    value written rfl
  have physicalWrite : tag.access.atPhysical (memory p initial).layout site.physical value := by
    simpa only [siteEq] using tag.physical
  have writtenAtSite:=written
  rw [←siteEq] at writtenAtSite
  have global:=graph_write_to_C_is_global p profile initial a b pre e complete w write _ tag.access
    tag.found rfl site.physical value allocation physicalWrite
  have visible:=global_store_cause_to_observer p profile initial a b pre e complete w write read _
    tag.access tag.found rfl global site siteMember graphRead value physicalWrite
  have unique : ∀ other,(w.graph e).toByteGraph.writes write site.physical other → other=value := by
    intro other actualWrite
    rw [siteEq] at actualWrite
    exact tag.unique_value a b pre other actualWrite
  have bounded : ∀ other actualValue,(w.graph e).toByteGraph.writes other site.physical actualValue →
      other=write ∨ w.cause e site.physical other write ∨ w.cause e site.physical read other := by
    intro other actualValue actualWrite
    exact Or.inl (graph_output_writes_identical p profile initial a b pre e w constraints complete
      other write site.physical actualValue value actualWrite writtenAtSite allocation)
  have observed:=ByteGraph.read_value_between_writes (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws read write site.physical (e.observed site.physical) value reading untainted writtenAtSite unique visible bounded
  rw [siteEq] at observed
  exact observed.trans (tag.matrix_byte_value a b pre constraints admitted complete producerSnapshot copies)

#print axioms universal_correctness
end HopperMatmulParam
