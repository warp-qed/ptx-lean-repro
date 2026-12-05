import Kernels.HopperMatmul.DescriptorBootstrapPrefixWaitProof
import Kernels.HopperMatmul.DescriptorBootstrapExecutionProof
import Kernels.HopperMatmul.ComputeSuccessfulAcquireProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A proof postcondition over actually emitted program waits,not a kernel
Pre or a consistency restriction. Non-wait records are unconstrained. -/
def waitListProperty (allowed : List (Event SymbolicByte)) : ProgramMBarrierProperty:=
  fun point record=>∀ wait,record.operation=.wait wait →
    (⟨.program point,.mbarrier record⟩ : Event SymbolicByte)∈allowed
abbrev ProgramWaitListState (allowed : List (Event SymbolicByte)) (state : MachineState) : Prop:=
  ProgramMBarrierPropertyState (waitListProperty allowed) state

theorem no_wait_implies_wait_list (allowed : List (Event SymbolicByte)) (state : MachineState)
    (none : NoProgramWaitState state) : ProgramWaitListState allowed state:=by
  intro event member point record equal wait operation
  exact False.elim (none event member point record equal wait operation)

theorem wait_trace_at_least_two {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) : 2≤count:=by
  induction trace with
  | success state answer=>omega
  | retry state count final answer tail ih=>omega

theorem wait_trace_two_step_result {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState}
    (trace : WaitTrace p thread O counter entry 2 final) :
    final=pollResult p thread counter true entry:=by
  cases trace with
  | success state answer=>rfl
  | retry state count final answer tail=>have bound:=wait_trace_at_least_two tail;omega

theorem program_wait_list_poll (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (entry : MachineState) (allowed : List (Event SymbolicByte))
    (before : ProgramWaitListState allowed entry)
    (member : successfulAcquireEvent p thread counter entry.instruction∈allowed) :
    ProgramWaitListState allowed (pollResult p thread counter true entry):=by
  apply control_property_append entry _
    ⟨(geometry p).threadId thread,entry.instruction,0,0⟩
    (successfulAcquireRecord p thread counter) (by rfl) before
  intro wait operation
  exact member

theorem compute_program_wait_list {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p thread O counter entry)
    (allowed : List (Event SymbolicByte)) (polls : snapshot.polls=2)
    (before : ProgramWaitListState allowed entry)
    (member : successfulAcquireEvent p thread counter (stagePrefix counter entry 8).instruction∈allowed) :
    ProgramWaitListState allowed snapshot.final:=by
  have stageProperty:=control_property_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 before
  have trace:=snapshot.trace
  rw [polls] at trace
  have waitProperty : ProgramWaitListState allowed snapshot.waited:=by
    rw [wait_trace_two_step_result trace]
    exact program_wait_list_poll p thread counter _ allowed stageProperty member
  have inputProperty:=control_property_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitProperty
  have issuedProperty:=control_property_after_multiply p thread O _ _ snapshot.data inputProperty snapshot.valid
  intro event found point record equal
  rw [equal] at found
  have old : (⟨.program point,.mbarrier record⟩ : Event SymbolicByte)∈snapshot.issued.events:=by
    simpa [ComputeSnapshot.final,computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] using found
  exact issuedProperty _ old point record rfl

theorem iteration_program_wait_list_inactive
    {p : Params} {profile : MachineProfile} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {index : Nat} {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p profile thread O index counter tripCount producer entry)
    (allowed : List (Event SymbolicByte)) (inactive : (refillFlag counter tripCount && producer)=false)
    (polls : snapshot.computed.polls=2) (before : ProgramWaitListState allowed entry)
    (member : successfulAcquireEvent p thread counter (stagePrefix counter entry 8).instruction∈allowed) :
    ProgramWaitListState allowed snapshot.final:=by
  have computed:=compute_program_wait_list snapshot.computed allowed polls before member
  have refilledEvents : snapshot.refilled.events=snapshot.computed.final.events:=by
    rcases snapshot.refillData with ⟨active,rest⟩ | ⟨unused,equal⟩
    · rw [inactive] at active
      cases active
    · rw [equal]
      cases flag : refillFlag counter tripCount <;> cases producer <;>
        simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,refillCompare,
          refillAdd,flag,MachineState.advance,MachineState.write]
  have refilled:=control_property_of_events_equal snapshot.computed.final snapshot.refilled refilledEvents computed
  apply control_property_of_events_equal snapshot.refilled _ _ refilled
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,MachineState.advance,MachineState.write]

theorem program_wait_list_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (allowed : List (Event SymbolicByte))
    (before : ProgramWaitListState allowed state) :
    ProgramWaitListState allowed (RealMemory.writeResult (geometry p) thread state access):=by
  intro event member point record equal
  rw [equal] at member
  have old : (⟨.program point,.mbarrier record⟩ : Event SymbolicByte)∈state.events:=by
    simpa [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance] using member
  exact before _ old point record rfl

theorem store_program_wait_list {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) (allowed : List (Event SymbolicByte)) :
    ProgramWaitListState allowed entry → ProgramWaitListState allowed final:=by
  induction trace with
  | empty=>intro before;exact before
  | write tail bound access valid ih=>intro before;exact program_wait_list_write_result p thread _ access allowed (ih before)

theorem program_wait_list_exit (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (allowed : List (Event SymbolicByte)) (before : ProgramWaitListState allowed state) :
    ProgramWaitListState allowed (exitState p thread state):=by
  intro event member point record equal
  rw [equal] at member
  have old : (⟨.program point,.mbarrier record⟩ : Event SymbolicByte)∈state.events:=by
    simpa [exitState,MachineState.advance] using member
  exact before _ old point record rfl

#print axioms no_wait_implies_wait_list
#print axioms wait_trace_at_least_two
#print axioms wait_trace_two_step_result
#print axioms compute_program_wait_list
#print axioms iteration_program_wait_list_inactive
#print axioms store_program_wait_list
#print axioms program_wait_list_exit
end HopperMatmul.DescriptorBootstrap
