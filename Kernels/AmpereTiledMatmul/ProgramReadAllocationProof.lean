import Kernels.AmpereTiledMatmul.NonCReadCompleteProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_complete_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  cases active : tileInactive p thread p.m p.n with
  | false=>exact consistent_active_complete_reads_outside_C p profile initial a b pre e consistent complete w constraints thread active
  | true=>exact consistent_inactive_reads_outside_C p profile initial a b pre e consistent complete thread active

/-- A real read of output allocation C can only be a final global Observer
read. Every active and inactive program thread is covered by the invariant. -/
theorem C_read_is_observer (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) (output : byte.allocation=2)
    (reading : (w.graph e).toByteGraph.reads id byte value) :
    ∃ site∈e.domain.sites,
      (w.graph e).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      byte=site.physical := by
  obtain ⟨operation,actual,access,selected,physical⟩:=reading
  rcases graph_memory_cases p profile initial e w.rf w.co w.sc id operation actual with
    ⟨thread,event,member,here,memory⟩ | ⟨site,member,observer,here⟩
  · have outside:=consistent_complete_reads_outside_C p profile initial a b pre e consistent complete w constraints thread
    have notC:=outside event operation access byte value member memory selected physical
    exact False.elim (notC output)
  · rw [observer] at selected
    cases selected
    have unique:=observer_access_physical_unique (memory p).layout site (e.observed site.physical)
      byte value (e.domain.resolved site member) physical
    exact ⟨site,member,here,unique.1⟩

#print axioms consistent_complete_reads_outside_C
#print axioms C_read_is_observer
end AmpereTiledMatmul.Verification
