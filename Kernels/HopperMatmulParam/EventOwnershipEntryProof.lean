import Kernels.HopperMatmulParam.EventOwnershipBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Both descriptor conversions emit no memory events; the scalar entry
loads emit reads only. This is about the real by-value entry, not the old ABI. -/
theorem fixed_entry_event_ownership (p : Params) (thread : ThreadCoord (geometry p)) :
    StateEventOwnership (fixedEntry p thread) := by
  intro event operation member memoryHere
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial] at member
  rcases member with (rfl | rfl | rfl)
  all_goals cases memoryHere <;> rfl

theorem event_ownership_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : StateEventOwnership state) :
    StateEventOwnership (prefillEntry p thread state) := by
  intro event operation member eventMemory
  have old : event∈state.events := by
    cases flag : producerFlag p thread <;>
      simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
        afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.emitKinds,MachineState.write,MachineState.advance] at member
    all_goals aesop (add simp Event.memory?)
  exact signature event operation old eventMemory

theorem event_ownership_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (signature : StateEventOwnership state) :
    StateEventOwnership (expectResult p thread stage state) := by
  intro event operation member eventMemory
  have old : event∈state.events := by
    simp [expectResult,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact signature event operation old eventMemory

theorem event_ownership_prefill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p initial thread O entry final)
    (signature : StateEventOwnership entry) : StateEventOwnership final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=event_ownership_after_tma p initial thread O _ _ _ (event_ownership_expect p thread 0 entry signature) da0.evaluation
    have b0Sig:=event_ownership_after_tma p initial thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=event_ownership_after_tma p initial thread O _ _ _ (event_ownership_expect p thread 1 b0 b0Sig) da1.evaluation
    exact event_ownership_after_tma p initial thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact signature

theorem event_ownership_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : StateEventOwnership state) :
    StateEventOwnership (loopReady p thread state) := by
  intro event operation member eventMemory
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  have old : event∈state.events := by
    simp [loopReady,MachineState.emitKinds,MachineState.advance,frame] at member
    aesop (add simp Event.memory?)
  exact signature event operation old eventMemory

#print axioms fixed_entry_event_ownership
#print axioms event_ownership_prefill_entry
#print axioms event_ownership_expect
#print axioms event_ownership_prefill
#print axioms event_ownership_loop_ready
end HopperMatmulParam
