import Kernels.HopperMatmulParam.CopyWriteBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Both descriptor conversions emit no memory events; the scalar entry
loads emit reads only. This is about the real by-value entry, not the old ABI. -/
theorem fixed_entry_copy_writes (p : Params) (thread : ThreadCoord (geometry p)) :
    StateCopyWrites (fixedEntry p thread) := by
  intro event operation access member eventMemory write
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial] at member
  aesop (add simp Event.memory?)

theorem copy_writes_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : StateCopyWrites state) :
    StateCopyWrites (prefillEntry p thread state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    cases flag : producerFlag p thread <;>
      simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
        afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.emitKinds,MachineState.write,MachineState.advance] at member
    all_goals aesop (add simp Event.memory?)
  simpa only [prefill_entry_bulk_issue_projection] using signature event operation access old eventMemory write

theorem copy_writes_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (signature : StateCopyWrites state) :
    StateCopyWrites (expectResult p thread stage state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    simp [expectResult,MachineState.advance] at member
    aesop (add simp Event.memory?)
  simpa only [expect_bulk_issue_projection] using signature event operation access old eventMemory write

theorem copy_writes_prefill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p initial thread O entry final)
    (signature : StateCopyWrites entry) : StateCopyWrites final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=copy_writes_after_tma p initial thread O _ _ _ (copy_writes_expect p thread 0 entry signature) da0.evaluation
    have b0Sig:=copy_writes_after_tma p initial thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=copy_writes_after_tma p initial thread O _ _ _ (copy_writes_expect p thread 1 b0 b0Sig) da1.evaluation
    exact copy_writes_after_tma p initial thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact signature

theorem copy_writes_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : StateCopyWrites state) :
    StateCopyWrites (loopReady p thread state) := by
  intro event operation access member eventMemory write
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  have old : event∈state.events := by
    simp [loopReady,MachineState.emitKinds,MachineState.advance,frame] at member
    aesop (add simp Event.memory?)
  simpa only [loop_ready_bulk_issue_projection] using signature event operation access old eventMemory write

#print axioms fixed_entry_copy_writes
#print axioms copy_writes_prefill_entry
#print axioms copy_writes_expect
#print axioms copy_writes_prefill
#print axioms copy_writes_loop_ready
end HopperMatmulParam
