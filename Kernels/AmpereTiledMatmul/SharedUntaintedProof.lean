import Kernels.AmpereTiledMatmul.GlobalWriteUniformityProof
import Kernels.AmpereTiledMatmul.RaceSymmetryProof
import Kernels.AmpereTiledMatmul.SharedWriteRaceExclusionProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem shared_physical_allocation_ge_four (p : Params) (access : MemoryAccess SymbolicByte)
    (cta : CTAId) (shared : access.footprint.space=.shared cta)
    (byte : PhysicalByte) (value : SymbolicByte)
    (actual : access.atPhysical (memory p).layout byte value) : 4≤byte.allocation := by
  obtain ⟨address,hvalue,layout⟩:=actual
  have contains : access.footprint.contains address:=by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at hvalue
  have space:=contains.1.trans shared
  simp only [memory,space] at layout
  split at layout
  · cases layout
    change 4≤4+cta.block
    omega
  · cases layout

theorem graph_write_at_shared_allocation (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (sharedAllocation : 4≤byte.allocation)
    (written : (w.graph e).toByteGraph.writes id byte value) :
    ∃ (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte) (cta : CTAId),
      (w.graph e).memory? id=some operation ∧ operation.write=some access ∧
      access.footprint.space=.shared cta := by
  obtain ⟨operation,actual,access,selected,physical⟩:=written
  rcases graph_memory_cases p profile initial e w.rf w.co w.sc id operation actual with
    ⟨thread,event,member,here,eventMemory⟩ | ⟨site,_,observer,_⟩
  · have spaces:=run_write_spaces p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      event operation access member eventMemory selected
    rcases spaces with global | shared
    · have output : byte.allocation=2:=graph_global_write_allocation_C p profile initial a b pre e consistent complete
        w constraints id operation access byte value actual selected global physical
      omega
    · exact ⟨operation,access,((geometry p).threadId thread).cta,actual,selected,shared⟩
  · rw [observer] at selected
    cases selected

/-- Neither read/write races nor uniform write/write races can taint an
actual shared byte. Both branches of the unchanged taint definition are
discharged against all actual graph writers. -/
theorem actual_shared_byte_untainted (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (read : Nat) (access : MemoryAccess SymbolicByte) (cta : CTAId)
    (shared : access.footprint.space=.shared cta)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p).layout byte value) :
    ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte := by
  have allocation:=shared_physical_allocation_ge_four p access cta shared byte value physical
  rintro (⟨write,v,written,race,_⟩ | ⟨write,other,v,u,written,_,race,_⟩)
  · obtain ⟨operation,writeAccess,writeCTA,actual,selected,space⟩:=
      graph_write_at_shared_allocation p profile initial a b pre e consistent complete w constraints write byte v allocation written
    exact graph_shared_write_no_race p profile initial a b pre e consistent complete w constraints
      write read operation writeAccess writeCTA actual selected space
      (data_race_reversed (w.graph e) (w.cause e) read write race)
  · obtain ⟨operation,writeAccess,writeCTA,actual,selected,space⟩:=
      graph_write_at_shared_allocation p profile initial a b pre e consistent complete w constraints write byte v allocation written
    exact graph_shared_write_no_race p profile initial a b pre e consistent complete w constraints
      write other operation writeAccess writeCTA actual selected space race

#print axioms actual_shared_byte_untainted
end AmpereTiledMatmul.Verification
