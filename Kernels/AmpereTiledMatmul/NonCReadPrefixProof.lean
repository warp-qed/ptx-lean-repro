import Kernels.AmpereTiledMatmul.SharedRaceUniformityProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- An invariant of actual program reads; it makes no assertion about values. -/
def ReadsOutsideC (p : Params) (s : MachineState) : Prop :=
  ∀ event operation access physical value,event∈s.events → event.memory?=some operation →
    operation.read=some access → access.atPhysical (memory p).layout physical value → physical.allocation≠2

theorem parameter_access_allocation_three (p : Params) (access : MemoryAccess SymbolicByte)
    (parameter : access.footprint.space=.kernelParam p.launch.device p.launch.grid)
    (physical : PhysicalByte) (value : SymbolicByte)
    (actual : access.atPhysical (memory p).layout physical value) : physical.allocation=3 := by
  obtain ⟨address,hvalue,layout⟩:=actual
  have contains : access.footprint.contains address:=by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at hvalue
  have space:=contains.1.trans parameter
  simp only [memory,space] at layout
  split at layout
  · cases layout;rfl
  · cases layout

theorem reads_outside_C_of_events_eq (p : Params) (before after : MachineState)
    (old : ReadsOutsideC p before) (events : after.events=before.events) : ReadsOutsideC p after := by
  intro event operation access physical value member memory reading actual
  rw [events] at member
  exact old event operation access physical value member memory reading actual

theorem initial_reads_outside_C (p : Params) (thread : ThreadCoord (geometry p)) :
    ReadsOutsideC p (MachineState.initial (geometry p) thread) := by
  intro event operation access physical value member memory reading actual
  change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at member
  simp only [List.mem_singleton] at member
  subst event;cases memory

theorem parameter_result_reads_outside_C (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (size : encoded.size=slotSize slot) (old : ReadsOutsideC p s) :
    ReadsOutsideC p (parameterResult p thread s slot value encoded size) := by
  intro event operation access physical byteValue member memory reading actual
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with earlier | fresh
  · exact old event operation access physical byteValue earlier memory reading actual
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory;cases reading
    have allocation:=parameter_access_allocation_three p _ rfl physical byteValue actual
    rw [allocation];decide

theorem parameter_prefix_reads_outside_C (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤6 → ReadsOutsideC p (parameterPrefix p thread answers count) := by
  intro count bound
  induction count with
  | zero=>exact initial_reads_outside_C p thread
  | succ count ih=>
    have previous:=ih (by omega)
    have active : count<6:=by omega
    let slot : ParameterSlot:=⟨count,active⟩
    have next:=parameter_result_reads_outside_C p thread (parameterPrefix p thread answers count)
      slot (answers slot).value (answers slot).encoded (answers slot).size previous
    simpa only [parameterPrefix,active,reduceDIte,slot] using next

theorem complete_parameter_reads_outside_C (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ReadsOutsideC p (runState p profile thread O 6) := by
  obtain ⟨answers,_,normalForm⟩:=complete_parameter_normal_form p profile thread O steps complete
  rw [normalForm 6 (by decide)]
  exact parameter_prefix_reads_outside_C p thread answers 6 (by decide)

theorem exit_result_reads_outside_C (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (old : ReadsOutsideC p s) :
    ReadsOutsideC p (exitResult p thread s) := by
  intro event operation access physical value member memory reading actual
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with earlier | fresh
  · exact old event operation access physical value earlier memory reading actual
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory

theorem consistent_inactive_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (inactive : tileInactive p thread p.m p.n=true) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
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
  apply exit_result_reads_outside_C
  exact reads_outside_C_of_events_eq p _ _
    (complete_parameter_reads_outside_C p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread))
    (dispatch_frame p thread p.m p.n _).2.2.1

theorem consistent_active_entry_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) 75) := by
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
  exact reads_outside_C_of_events_eq p _ _
    (complete_parameter_reads_outside_C p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread))
    (shared.trans (copies.trans tile))

#print axioms consistent_inactive_reads_outside_C
#print axioms consistent_active_entry_reads_outside_C
end AmpereTiledMatmul.Verification
