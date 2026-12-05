import Kernels.AmpereTiledMatmul.SharedWriteCompleteClassificationProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- An arbitrary actual shared read belongs to an active thread's real K
slice; another CTA's shared memory cannot enter through the interpreter. -/
theorem program_shared_write_classification (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte) (cta : CTAId)
    (member : event∈e.execution.threadEvents thread)
    (memory : event.memory?=some operation) (written : operation.write=some access)
    (shared : access.footprint.space=.shared cta) :
    ((geometry p).threadId thread).cta=cta ∧
      tileInactive p thread p.m p.n=false ∧
      ∃ slice,slice<p.k.toNat/16 ∧
        (SharedCopyWriteAt p thread false (75+15*slice+3) event access ∨
         SharedCopyWriteAt p thread true (75+15*slice+4) event access) := by
  have spaces:=run_write_spaces p profile thread (e.execution.oracle thread) (e.execution.steps thread)
    event operation access member memory written
  have own : access.footprint.space=.shared ((geometry p).threadId thread).cta:=by
    rcases spaces with global | own
    · rw [shared] at global;cases global
    · exact own
  have sameCTA : ((geometry p).threadId thread).cta=cta:=
    MemorySpace.shared.inj (own.symm.trans shared)
  refine ⟨sameCTA,?_⟩
  cases active : tileInactive p thread p.m p.n with
  | true=>
    have none:=consistent_inactive_no_shared_writes p profile initial a b pre e consistent complete thread active
    exact False.elim (none event operation access member memory written own)
  | false=>
    refine ⟨rfl,?_⟩
    exact consistent_active_complete_shared_writes p profile initial a b pre e consistent complete w constraints thread active
      event operation access member memory written own


/-- Every unified-graph shared write comes from a real K-slice copy. Observer
events remain in the graph but cannot supply a write endpoint. -/
theorem graph_shared_write_classification (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (cta : CTAId) (actual : (w.graph e).memory? id=some operation)
    (written : operation.write=some access) (shared : access.footprint.space=.shared cta) :
    ∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte) (slice : Nat),
      ((geometry p).threadId thread).cta=cta ∧ tileInactive p thread p.m p.n=false ∧
      slice<p.k.toNat/16 ∧ (w.graph e).event? id=some event ∧
      (SharedCopyWriteAt p thread false (75+15*slice+3) event access ∨
       SharedCopyWriteAt p thread true (75+15*slice+4) event access) := by
  rcases graph_memory_cases p profile initial e w.rf w.co w.sc id operation actual with
    ⟨thread,event,member,here,memory⟩ | ⟨site,_,observer,_⟩
  · obtain ⟨sameCTA,active,slice,before,classed⟩:=
      program_shared_write_classification p profile initial a b pre e consistent complete w constraints
        thread event operation access cta member memory written shared
    exact ⟨thread,event,slice,sameCTA,active,before,here,classed⟩
  · rw [observer] at written
    cases written

#print axioms program_shared_write_classification
#print axioms graph_shared_write_classification
end AmpereTiledMatmul.Verification
