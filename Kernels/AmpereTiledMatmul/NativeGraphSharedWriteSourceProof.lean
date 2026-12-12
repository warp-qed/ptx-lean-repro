import Kernels.AmpereTiledMatmul.NativeSharedWriteCompleteFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

theorem inactive_no_shared_writes (thread : ThreadCoord (geometry p))
    (inactive : tileInactive p thread p.m p.n=true) :
    NoSharedWrites p thread (e.execution.finalState thread) := by
  have control:=parameter_control p larger extension profile thread (e.execution.oracle thread)
  have dispatch:=actual_dispatch p larger extension profile thread (e.execution.oracle thread)
  have run21:=inactive_actual_exit p larger extension profile thread (e.execution.oracle thread)
    p.m p.n _ control.2 inactive dispatch
  have exited : (runNative p profile thread larger (e.execution.oracle thread) 21).status=.exited:=by rw [run21];rfl
  change NoSharedWrites p thread (runNative p profile thread larger (e.execution.oracle thread) (e.execution.steps thread))
  rw [exited_states_equal p larger profile thread (e.execution.oracle thread) (e.execution.steps thread) 21
    (complete thread) exited,run21]
  apply exit_result_no_shared_writes
  exact no_shared_writes_of_events_eq p thread _ _
    (parameter_no_shared_writes p profile initial a b pre larger extension e complete w constraints thread)
    (dispatch_frame p thread p.m p.n _).2.2.1

/-- Shared virtual accesses retain source CTA ownership. Compatible physical
aliases do not invent writes or change their source loop iteration. -/
theorem program_shared_write_source (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte) (cta : CTAId)
    (member : event∈e.execution.threadEvents thread) (memory : event.memory?=some operation)
    (written : operation.write=some access) (shared : access.footprint.space=.shared cta) :
    ((geometry p).threadId thread).cta=cta ∧ tileInactive p thread p.m p.n=false ∧
      ∃ slice,slice<p.k.toNat/16 ∧
        (SharedCopyWriteAt p thread false (75+15*slice+3) event access ∨
         SharedCopyWriteAt p thread true (75+15*slice+4) event access) := by
  have oldMember : event∈(originalCandidate e.execution).threadEvents thread:=by
    rw [thread_events_eq p profile initial a b pre larger extension e complete w constraints thread]
    exact member
  have spaces:=run_write_spaces p profile thread (e.execution.oracle thread) (e.execution.steps thread)
    event operation access oldMember memory written
  have own : access.footprint.space=.shared ((geometry p).threadId thread).cta:=by
    rcases spaces with global | own
    · rw [shared] at global;cases global
    · exact own
  have sameCTA : ((geometry p).threadId thread).cta=cta:=MemorySpace.shared.inj (own.symm.trans shared)
  refine ⟨sameCTA,?_⟩
  cases active : tileInactive p thread p.m p.n with
  | true=>
    exact False.elim (inactive_no_shared_writes p profile initial a b pre larger extension e complete w constraints
      thread active event operation access member memory written own)
  | false=>
    refine ⟨rfl,?_⟩
    exact active_complete_shared_writes p profile initial a b pre larger extension e complete w constraints
      thread active event operation access member memory written own

/-- Every write facet in the FULL enlarged graph is classified with its real
source thread, CTA, active slice and asynchronous copy identity. Observers
remain present and cannot supply write facets. -/
theorem graph_shared_write_source (id : Nat) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (cta : CTAId)
    (found : (w.graph e).memory? id=some operation) (written : operation.write=some access)
    (shared : access.footprint.space=.shared cta) :
    ∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte) (slice : Nat),
      ((geometry p).threadId thread).cta=cta ∧ tileInactive p thread p.m p.n=false ∧
      slice<p.k.toNat/16 ∧ (w.graph e).event? id=some event ∧
        (SharedCopyWriteAt p thread false (75+15*slice+3) event access ∨
         SharedCopyWriteAt p thread true (75+15*slice+4) event access) := by
  rcases graph_memory_cases p profile initial larger e w id operation found with
    ⟨event,member,here,memory⟩ | ⟨site,inside,observer,_⟩
  · obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp member
    obtain ⟨sameCTA,active,slice,before,classified⟩:=program_shared_write_source p profile initial a b pre
      larger extension e complete w constraints thread event operation access cta inThread memory written shared
    exact ⟨thread,event,slice,sameCTA,active,before,here,classified⟩
  · rw [observer] at written;cases written

end
#print axioms program_shared_write_source
#print axioms graph_shared_write_source
end AmpereTiledMatmul.NativeFrame
