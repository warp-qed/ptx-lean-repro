import Kernels.AmpereTiledMatmul.SharedWriteHistoryClassificationProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def NoSharedWrites (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : Prop :=
  ∀ event operation access,event∈s.events → event.memory?=some operation →
    operation.write=some access → access.footprint.space=.shared ((geometry p).threadId thread).cta → False

theorem no_shared_writes_of_events_eq (p : Params) (thread : ThreadCoord (geometry p))
    (before after : MachineState) (none : NoSharedWrites p thread before)
    (events : after.events=before.events) : NoSharedWrites p thread after := by
  intro event operation access member memory written shared
  rw [events] at member
  exact none event operation access member memory written shared

theorem initial_no_shared_writes (p : Params) (thread : ThreadCoord (geometry p)) :
    NoSharedWrites p thread (MachineState.initial (geometry p) thread) := by
  intro event operation access member memory written shared
  change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at member
  simp only [List.mem_singleton] at member
  subst event;cases memory

theorem parameter_result_no_shared_writes (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (size : encoded.size=slotSize slot) (none : NoSharedWrites p thread s) :
    NoSharedWrites p thread (parameterResult p thread s slot value encoded size) := by
  intro event operation access member memory written shared
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact none event operation access old memory written shared
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory;cases written

theorem parameter_prefix_no_shared_writes (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤6 → NoSharedWrites p thread (parameterPrefix p thread answers count) := by
  intro count bound
  induction count with
  | zero=>exact initial_no_shared_writes p thread
  | succ count ih=>
    have previous:=ih (by omega)
    have active : count<6:=by omega
    let slot : ParameterSlot:=⟨count,active⟩
    have next:=parameter_result_no_shared_writes p thread (parameterPrefix p thread answers count)
      slot (answers slot).value (answers slot).encoded (answers slot).size previous
    simpa only [parameterPrefix,active,reduceDIte,slot] using next

theorem complete_parameter_no_shared_writes (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    NoSharedWrites p thread (runState p profile thread O 6) := by
  obtain ⟨answers,_,normalForm⟩:=complete_parameter_normal_form p profile thread O steps complete
  rw [normalForm 6 (by decide)]
  exact parameter_prefix_no_shared_writes p thread answers 6 (by decide)

theorem exit_result_no_shared_writes (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (none : NoSharedWrites p thread s) :
    NoSharedWrites p thread (exitResult p thread s) := by
  intro event operation access member memory written shared
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact none event operation access old memory written shared
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory

theorem consistent_inactive_no_shared_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (inactive : tileInactive p thread p.m p.n=true) :
    NoSharedWrites p thread (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  have paths:=consistent_actual_loop_entry_or_inactive_exit p profile initial a b pre e consistent complete thread
  have exit21 : runState p profile thread (e.execution.oracle thread) 21=
      exitResult p thread (afterTileGuard p thread p.m p.n
        (runState p profile thread (e.execution.oracle thread) 6)):=by
    rcases paths with exited | entered
    · exact exited.2
    · rw [inactive] at entered
      cases entered.1
  have status21 : (runState p profile thread (e.execution.oracle thread) 21).status=.exited:=by
    rw [exit21]
    rfl
  rw [exited_run_states_equal p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) 21 (complete thread) status21,exit21]
  apply exit_result_no_shared_writes
  exact no_shared_writes_of_events_eq p thread _ _
    (complete_parameter_no_shared_writes p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread))
    (dispatch_frame p thread p.m p.n _).2.2.1

theorem consistent_active_entry_no_shared_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    NoSharedWrites p thread (runState p profile thread (e.execution.oracle thread) 75) := by
  have paths:=consistent_actual_loop_entry_or_inactive_exit p profile initial a b pre e consistent complete thread
  have entry : runState p profile thread (e.execution.oracle thread) 75=
      sharedInitPrefix p thread p.m p.n p.k p.a p.b
        (runState p profile thread (e.execution.oracle thread) 6) 29:=by
    rcases paths with exited | entered
    · rw [active] at exited
      cases exited.1
    · exact entered.2
  rw [entry]
  let s6:=runState p profile thread (e.execution.oracle thread) 6
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  exact no_shared_writes_of_events_eq p thread _ _
    (complete_parameter_no_shared_writes p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread))
    (shared.trans (copies.trans tile))

#print axioms consistent_inactive_no_shared_writes
#print axioms consistent_active_entry_no_shared_writes
end AmpereTiledMatmul.Verification
