import Kernels.AmpereTiledMatmul.ReadSpacesProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- An arbitrary actual shared read belongs to an active thread's real K
slice; another CTA's shared memory cannot enter through the interpreter. -/
theorem program_shared_read_classification (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte) (cta : CTAId)
    (member : event∈e.execution.threadEvents thread)
    (memory : event.memory?=some operation) (reading : operation.read=some access)
    (shared : access.footprint.space=.shared cta) :
    ((geometry p).threadId thread).cta=cta ∧
      tileInactive p thread p.m p.n=false ∧
      ∃ slice,slice<p.k.toNat/16 ∧
        (SharedReadAt p thread (75+15*slice+8) event access ∨
         SharedReadAt p thread (75+15*slice+9) event access) := by
  have spaces:=run_read_spaces p profile thread (e.execution.oracle thread) (e.execution.steps thread)
    event operation access member memory reading
  have own : access.footprint.space=.shared ((geometry p).threadId thread).cta:=by
    rcases spaces with param | global | own
    · rw [shared] at param;cases param
    · rw [shared] at global;cases global
    · exact own
  have sameCTA : ((geometry p).threadId thread).cta=cta:=
    MemorySpace.shared.inj (own.symm.trans shared)
  refine ⟨sameCTA,?_⟩
  cases active : tileInactive p thread p.m p.n with
  | true=>
    have none:=consistent_inactive_no_shared_reads p profile initial a b pre e consistent complete thread active
    exact False.elim (none event operation access member memory reading own)
  | false=>
    refine ⟨rfl,?_⟩
    exact consistent_active_complete_shared_reads p profile initial a b pre e consistent complete w constraints thread active
      event operation access member memory reading own

/-- Classify an arbitrary unified-graph shared read. API Observer reads are
kept as a separate real event case, never discarded from the mixed-size guard. -/
theorem graph_shared_read_classification (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (cta : CTAId) (actual : (w.graph e).memory? id=some operation)
    (reading : operation.read=some access) (shared : access.footprint.space=.shared cta) :
    (∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte) (slice : Nat),
      ((geometry p).threadId thread).cta=cta ∧ tileInactive p thread p.m p.n=false ∧
      slice<p.k.toNat/16 ∧ (w.graph e).event? id=some event ∧
      (SharedReadAt p thread (75+15*slice+8) event access ∨
       SharedReadAt p thread (75+15*slice+9) event access)) ∨
    (∃ site∈e.domain.sites,
      operation=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (w.graph e).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  rcases graph_memory_cases p profile initial e w.rf w.co w.sc id operation actual with
    ⟨thread,event,member,here,memory⟩ | observer
  · obtain ⟨sameCTA,active,slice,before,classed⟩:=
      program_shared_read_classification p profile initial a b pre e consistent complete w constraints
        thread event operation access cta member memory reading shared
    exact Or.inl ⟨thread,event,slice,sameCTA,active,before,here,classed⟩
  · exact Or.inr observer

#print axioms program_shared_read_classification
#print axioms graph_shared_read_classification
end AmpereTiledMatmul.Verification
