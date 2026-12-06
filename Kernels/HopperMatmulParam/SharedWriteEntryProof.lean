import Kernels.HopperMatmulParam.SharedWriteBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Both descriptor conversions emit no memory events; the scalar entry
loads emit reads only. This is about the real by-value entry, not the old ABI. -/
theorem fixed_entry_shared_writes (p : Params) (thread : ThreadCoord (geometry p)) :
    StateSharedWrites (fixedEntry p thread) := by
  intro event operation access member eventMemory write
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial] at member
  aesop (add simp Event.memory?)

theorem shared_writes_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : StateSharedWrites state) :
    StateSharedWrites (prefillEntry p thread state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    cases flag : producerFlag p thread <;>
      simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
        afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.emitKinds,MachineState.write,MachineState.advance] at member
    all_goals aesop (add simp Event.memory?)
  exact signature event operation access old eventMemory write

theorem shared_writes_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (signature : StateSharedWrites state) :
    StateSharedWrites (expectResult p thread stage state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    simp [expectResult,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact signature event operation access old eventMemory write

theorem shared_writes_prefill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p initial thread O entry final)
    (signature : StateSharedWrites entry) : StateSharedWrites final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=shared_writes_after_tma p initial thread O _ _ _ rfl (shared_writes_expect p thread 0 entry signature) da0.evaluation
    have b0Sig:=shared_writes_after_tma p initial thread O _ _ _ rfl a0Sig db0.evaluation
    have a1Sig:=shared_writes_after_tma p initial thread O _ _ _ rfl (shared_writes_expect p thread 1 b0 b0Sig) da1.evaluation
    exact shared_writes_after_tma p initial thread O _ _ _ rfl a1Sig db1.evaluation
  · rw [equal];exact signature

theorem shared_writes_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : StateSharedWrites state) :
    StateSharedWrites (loopReady p thread state) := by
  intro event operation access member eventMemory write
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  have old : event∈state.events := by
    simp [loopReady,MachineState.emitKinds,MachineState.advance,frame] at member
    aesop (add simp Event.memory?)
  exact signature event operation access old eventMemory write

#print axioms fixed_entry_shared_writes
#print axioms shared_writes_prefill_entry
#print axioms shared_writes_expect
#print axioms shared_writes_prefill
#print axioms shared_writes_loop_ready
end HopperMatmulParam
