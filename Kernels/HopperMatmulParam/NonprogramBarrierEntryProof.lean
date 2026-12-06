import Kernels.HopperMatmulParam.NonprogramBarrierBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem fixed_entry_nonprogram_barrier (p : Params) (thread : ThreadCoord (geometry p)) :
    NonprogramBarrierState (fixedEntry p thread):=by
  intro event member origin record equal nonprogram
  rw [equal] at member
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial] at member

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

theorem nonprogram_barrier_prefill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p initial thread O entry final)
    (signature : NonprogramBarrierState entry) : NonprogramBarrierState final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=nonprogram_barrier_after_tma p initial thread O _ _ _ (nonprogram_barrier_expect p thread 0 entry signature) da0.evaluation
    have b0Sig:=nonprogram_barrier_after_tma p initial thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=nonprogram_barrier_after_tma p initial thread O _ _ _ (nonprogram_barrier_expect p thread 1 b0 b0Sig) da1.evaluation
    exact nonprogram_barrier_after_tma p initial thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact signature

theorem nonprogram_barrier_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : NonprogramBarrierState state) :
    NonprogramBarrierState (loopReady p thread state) := by
  have initializedSig : NonprogramBarrierState (loopInitPrefix state 5) :=
    nonprogram_barrier_of_events_equal state _ (loop_init_frame state 5 (by decide)).2.2.2.2 signature
  exact nonprogram_barrier_emit_kinds p thread (loopInitPrefix state 5) [_] initializedSig


#print axioms fixed_entry_nonprogram_barrier
#print axioms nonprogram_barrier_prefill_entry
#print axioms nonprogram_barrier_expect
#print axioms nonprogram_barrier_prefill
#print axioms nonprogram_barrier_loop_ready
end HopperMatmulParam
