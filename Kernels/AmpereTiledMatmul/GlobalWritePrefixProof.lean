import Kernels.AmpereTiledMatmul.GlobalWriteFrameProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- An event-set property, independent of all memory consistency axioms. -/
def NoGlobalWrites (p : Params) (s : MachineState) : Prop :=
  ∀ event operation access,event∈s.events → event.memory?=some operation →
    operation.write=some access → access.footprint.space=.global p.launch.device → False

theorem no_global_writes_of_inherited (p : Params) (before after : MachineState)
    (none : NoGlobalWrites p before) (inherited : GlobalWritesFrom p before after) :
    NoGlobalWrites p after := by
  intro event operation access member memory write global
  exact none event operation access (inherited event operation access member memory write global) memory write global

theorem no_global_writes_of_events_eq (p : Params) (before after : MachineState)
    (none : NoGlobalWrites p before) (events : after.events=before.events) :
    NoGlobalWrites p after :=
  no_global_writes_of_inherited p before after none (global_writes_from_events_eq p before after events)

theorem initial_no_global_writes (p : Params) (thread : ThreadCoord (geometry p)) :
    NoGlobalWrites p (MachineState.initial (geometry p) thread) := by
  intro event operation access member memory write global
  change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at member
  simp only [List.mem_singleton] at member
  subst event
  cases memory

theorem parameter_result_global_writes_inherited (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (size : encoded.size=slotSize slot) :
    GlobalWritesFrom p s (parameterResult p thread s slot value encoded size) := by
  intro event operation access member memory write global
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact old
  · simp only [List.mem_singleton] at fresh
    subst event
    cases memory
    cases write

theorem parameter_prefix_no_global_writes (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤6 → NoGlobalWrites p (parameterPrefix p thread answers count) := by
  intro count bound
  induction count with
  | zero=>exact initial_no_global_writes p thread
  | succ count ih=>
    have previous:=ih (by omega)
    have active : count<6:=by omega
    let slot : ParameterSlot:=⟨count,active⟩
    have inherited:=parameter_result_global_writes_inherited p thread
      (parameterPrefix p thread answers count) slot (answers slot).value (answers slot).encoded (answers slot).size
    have next:=no_global_writes_of_inherited p _ _ previous inherited
    simpa only [parameterPrefix,active,reduceDIte,slot] using next

theorem complete_parameter_no_global_writes (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    NoGlobalWrites p (runState p profile thread O 6) := by
  obtain ⟨answers,_,normalForm⟩:=complete_parameter_normal_form p profile thread O steps complete
  rw [normalForm 6 (by decide)]
  exact parameter_prefix_no_global_writes p thread answers 6 (by decide)

theorem exit_result_no_global_writes (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (none : NoGlobalWrites p s) :
    NoGlobalWrites p (exitResult p thread s) := by
  intro event operation access member memory write global
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact none event operation access old memory write global
  · simp only [List.mem_singleton] at fresh
    subst event
    cases memory

/-- Equal terminal states follow from the existing exit-freeze semantics,
without assuming a chosen minimal execution length. -/
theorem exited_run_states_equal (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (first last : Nat)
    (firstExited : (runState p profile thread O first).status=.exited)
    (lastExited : (runState p profile thread O last).status=.exited) :
    runState p profile thread O first=runState p profile thread O last := by
  rcases Nat.le_total first last with earlier | later
  · have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
      first (last-first) firstExited
    have time : first+(last-first)=last:=by omega
    rw [time] at freeze
    exact freeze.symm
  · have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
      last (first-last) lastExited
    have time : last+(first-last)=first:=by omega
    rw [time] at freeze
    exact freeze

theorem consistent_inactive_no_global_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (inactive : tileInactive p thread p.m p.n=true) :
    NoGlobalWrites p (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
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
  apply exit_result_no_global_writes
  exact no_global_writes_of_events_eq p _ _
    (complete_parameter_no_global_writes p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread))
    (dispatch_frame p thread p.m p.n _).2.2.1

theorem consistent_active_entry_no_global_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    NoGlobalWrites p (runState p profile thread (e.execution.oracle thread) 75) := by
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
  exact no_global_writes_of_events_eq p _ _
    (complete_parameter_no_global_writes p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread))
    (shared.trans (copies.trans tile))

#print axioms parameter_prefix_no_global_writes
#print axioms complete_parameter_no_global_writes
#print axioms exited_run_states_equal
#print axioms consistent_inactive_no_global_writes
#print axioms consistent_active_entry_no_global_writes
end AmpereTiledMatmul.Verification
