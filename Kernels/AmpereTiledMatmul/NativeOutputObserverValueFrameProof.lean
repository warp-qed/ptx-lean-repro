import Kernels.AmpereTiledMatmul.NativeOutputUntaintedFrameProof
import Kernels.AmpereTiledMatmul.OutputOwnerCoverageProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A real C write determines its final logical observation: actual API
completion orders the Observer read, and proved write uniqueness/untaint
discharge the unchanged source/value/causality laws. -/
theorem C_observer_value_from_actual_write (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (site : GlobalObservationSite) (member : site∈e.domain.sites) (output : site.physical.allocation=2)
    (write : Nat) (value : SymbolicByte)
    (written : (w.graph e).toByteGraph.writes write site.physical value) :
    e.observe site.physical=value := by
  classical
  let observer:=observerEvent (geometry p).launch site (e.observed site.physical)
  have observerMember : observer∈e.observerEvents:=List.mem_map.mpr ⟨site,member,rfl⟩
  have graphMember : observer∈e.events:=by
    unfold ObservedExecution.events
    exact List.mem_append_right _ observerMember
  obtain ⟨read,here⟩:=List.mem_iff_getElem?.mp graphMember
  have observerHere : (w.graph e).event? read=some observer:=here
  obtain ⟨readOperation,readAccess,readMemory,readSelected,readPhysical⟩:=e.observer_reads_site site member
  have readMemoryHere : (w.graph e).memory? read=some readOperation:=by
    change ((w.graph e).event? read).bind Event.memory?=some readOperation
    rw [observerHere]
    exact readMemory
  have reading : (w.graph e).toByteGraph.reads read site.physical (e.observed site.physical):=
    ⟨readOperation,readMemoryHere,readAccess,readSelected,readPhysical⟩
  have originalWrite:=written
  obtain ⟨writeOperation,writeMemory,writeAccess,writeSelected,writePhysical⟩:=written
  have global:=graph_write_to_C_is_global p profile initial a b pre larger extension e complete w constraints write writeOperation writeAccess site.physical value
    output writeMemory writeSelected writePhysical
  have visible:=global_write_cause_to_observer p profile initial a b pre larger extension e complete w constraints
    read write site member observerHere writeOperation writeAccess writeMemory writeSelected global value writePhysical
  have visible : w.cause e site.physical write read:=by
    change (w.graph e).wgmmaAwareCause w.barriers w.mbarriers site.physical write read
    exact visible
  have laws:=original_pre_memory_laws p profile initial a b pre larger extension e complete w constraints
  have untainted:=C_byte_untainted p profile initial a b pre larger extension e complete w constraints read site.physical output
  have uniqueValue : ∀ otherValue,(w.graph e).toByteGraph.writes write site.physical otherValue → otherValue=value:=by
    intro otherValue other
    exact (C_byte_writers_unique p profile initial a b pre larger extension e complete w constraints
      write write site.physical otherValue value output other originalWrite).2
  have latest : ∀ source,(w.graph e).toByteGraph.sourceExists site.physical source →
      source=.event write ∨ (w.graph e).toByteGraph.co site.physical source (.event write):=by
    intro source existsSource
    cases source with
    | initial=>
      exact Or.inr (laws.coherenceStructure.2.2.2 site.physical write value originalWrite)
    | event other=>
      obtain ⟨otherValue,otherWritten⟩:=existsSource
      have same:=(C_byte_writers_unique p profile initial a b pre larger extension e complete w constraints
        other write site.physical otherValue value output otherWritten originalWrite).1
      exact Or.inl (congrArg WriteSource.event same)
  have observed:=ByteGraph.observer_value_of_latest (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read write site.physical (e.observed site.physical) value
    reading untainted originalWrite uniqueValue visible latest
  have allocated : site.physical∈e.domain.sites.map GlobalObservationSite.physical:=
    List.mem_map.mpr ⟨site,member,rfl⟩
  simpa only [ObservedExecution.observe,ite_eq_left allocated] using observed

#print axioms C_observer_value_from_actual_write
end AmpereTiledMatmul.NativeFrame
