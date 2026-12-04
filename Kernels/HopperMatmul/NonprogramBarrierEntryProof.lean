import Kernels.HopperMatmul.NonprogramBarrierBaseProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem nonprogram_barrier_parameter_result (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot)
    (signature : NonprogramBarrierState state) :
    NonprogramBarrierState (parameterResult p thread state slot value encoded size) := by
  intro event member origin record equal nonprogram
  cases origin <;> cases nonprogram
  all_goals
    rw [equal] at member
    have old : event∈state.events := by
      simpa [equal,parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write] using member
    exact signature event old _ record equal rfl

theorem complete_parameter_nonprogram_barrier (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → NonprogramBarrierState (runState p profile thread O count) := by
  intro count bound
  induction count with
  | zero=>simp [NonprogramBarrierState,NonprogramBarrierEvent,runState,MachineState.run,MachineState.initial]
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq]
    exact nonprogram_barrier_parameter_result p thread _ slot value encoded size (ih (by omega))

theorem nonprogram_barrier_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : NonprogramBarrierState state) :
    NonprogramBarrierState (prefillEntry p thread state) := by
  intro event member origin record equal nonprogram
  cases origin <;> cases nonprogram
  all_goals
    rw [equal] at member
    have old : event∈state.events := by
      cases flag : producerFlag p thread <;>
        simpa [equal,prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
          afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
          MachineState.emitKinds,MachineState.write,MachineState.advance] using member
    exact signature event old _ record equal rfl

theorem nonprogram_barrier_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (signature : NonprogramBarrierState state) :
    NonprogramBarrierState (expectResult p thread stage state) := by
  intro event member origin record equal nonprogram
  cases origin <;> cases nonprogram
  all_goals
    rw [equal] at member
    have old : event∈state.events := by
      simpa [equal,expectResult,MachineState.advance] using member
    exact signature event old _ record equal rfl

theorem nonprogram_barrier_prefill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p thread O entry final)
    (signature : NonprogramBarrierState entry) : NonprogramBarrierState final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=nonprogram_barrier_after_tma p thread O _ _ _ (nonprogram_barrier_expect p thread 0 entry signature) da0.evaluation
    have b0Sig:=nonprogram_barrier_after_tma p thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=nonprogram_barrier_after_tma p thread O _ _ _ (nonprogram_barrier_expect p thread 1 b0 b0Sig) da1.evaluation
    exact nonprogram_barrier_after_tma p thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact signature

theorem nonprogram_barrier_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : NonprogramBarrierState state) :
    NonprogramBarrierState (loopReady p thread state) := by
  have initializedSig : NonprogramBarrierState (loopInitPrefix state 5) :=
    nonprogram_barrier_of_events_equal state _ (loop_init_frame state 5 (by decide)).2.2.2.2 signature
  exact nonprogram_barrier_emit_kinds p thread (loopInitPrefix state 5) [_] initializedSig


#print axioms nonprogram_barrier_parameter_result
#print axioms complete_parameter_nonprogram_barrier
#print axioms nonprogram_barrier_prefill_entry
#print axioms nonprogram_barrier_expect
#print axioms nonprogram_barrier_prefill
#print axioms nonprogram_barrier_loop_ready
end HopperMatmul
