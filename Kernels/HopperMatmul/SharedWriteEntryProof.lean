import Kernels.HopperMatmul.SharedWriteBaseProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem shared_writes_parameter_result (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot)
    (signature : StateSharedWrites state) :
    StateSharedWrites (parameterResult p thread state slot value encoded size) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    simp only [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
      List.mem_append,List.mem_singleton] at member
    rcases member with old | fresh
    · exact old
    · subst event
      cases eventMemory
      cases write
  exact signature event operation access old eventMemory write

theorem complete_parameter_shared_writes (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → StateSharedWrites (runState p profile thread O count) := by
  intro count bound
  induction count with
  | zero=>
    intro event operation access member eventMemory write
    change event∈[⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩] at member
    have equal:=List.mem_singleton.mp member
    subst event
    cases eventMemory
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq]
    exact shared_writes_parameter_result p thread _ slot value encoded size (ih (by omega))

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

theorem shared_writes_prefill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p thread O entry final)
    (signature : StateSharedWrites entry) : StateSharedWrites final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=shared_writes_after_tma p thread O _ _ _ rfl (shared_writes_expect p thread 0 entry signature) da0.evaluation
    have b0Sig:=shared_writes_after_tma p thread O _ _ _ rfl a0Sig db0.evaluation
    have a1Sig:=shared_writes_after_tma p thread O _ _ _ rfl (shared_writes_expect p thread 1 b0 b0Sig) da1.evaluation
    exact shared_writes_after_tma p thread O _ _ _ rfl a1Sig db1.evaluation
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

#print axioms shared_writes_parameter_result
#print axioms complete_parameter_shared_writes
#print axioms shared_writes_prefill_entry
#print axioms shared_writes_expect
#print axioms shared_writes_prefill
#print axioms shared_writes_loop_ready
end HopperMatmul
