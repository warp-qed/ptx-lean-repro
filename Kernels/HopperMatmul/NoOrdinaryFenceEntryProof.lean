import Kernels.HopperMatmul.NoOrdinaryFenceBaseProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem ordinary_fence_free_parameter_result (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot)
    (ordinary_fence_free : OrdinaryFenceFreeState state) :
    OrdinaryFenceFreeState (parameterResult p thread state slot value encoded size) := by
  intro event member origin semantics scope equal
  rw [equal] at member
  have old : (⟨origin,.fence semantics scope⟩:Event SymbolicByte)∈state.events := by
    simpa [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write] using member
  exact ordinary_fence_free _ old origin semantics scope rfl

theorem complete_parameter_ordinary_fence_free (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → OrdinaryFenceFreeState (runState p profile thread O count) := by
  intro count bound
  induction count with
  | zero=>simp [OrdinaryFenceFreeState,OrdinaryFenceFreeEvent,runState,MachineState.run,MachineState.initial]
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq]
    exact ordinary_fence_free_parameter_result p thread _ slot value encoded size (ih (by omega))

theorem ordinary_fence_free_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (ordinary_fence_free : OrdinaryFenceFreeState state) :
    OrdinaryFenceFreeState (prefillEntry p thread state) := by
  intro event member origin semantics scope equal
  rw [equal] at member
  have old : (⟨origin,.fence semantics scope⟩:Event SymbolicByte)∈state.events := by
    cases flag : producerFlag p thread <;>
      simpa [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
        afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.emitKinds,MachineState.write,MachineState.advance] using member
  exact ordinary_fence_free _ old origin semantics scope rfl

theorem ordinary_fence_free_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (ordinary_fence_free : OrdinaryFenceFreeState state) :
    OrdinaryFenceFreeState (expectResult p thread stage state) := by
  intro event member origin semantics scope equal
  rw [equal] at member
  have old : (⟨origin,.fence semantics scope⟩:Event SymbolicByte)∈state.events := by
    simpa [expectResult,MachineState.advance] using member
  exact ordinary_fence_free _ old origin semantics scope rfl

theorem ordinary_fence_free_prefill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p thread O entry final)
    (ordinary_fence_free : OrdinaryFenceFreeState entry) : OrdinaryFenceFreeState final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=ordinary_fence_free_after_tma p thread O _ _ _ (ordinary_fence_free_expect p thread 0 entry ordinary_fence_free) da0.evaluation
    have b0Sig:=ordinary_fence_free_after_tma p thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=ordinary_fence_free_after_tma p thread O _ _ _ (ordinary_fence_free_expect p thread 1 b0 b0Sig) da1.evaluation
    exact ordinary_fence_free_after_tma p thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact ordinary_fence_free

theorem ordinary_fence_free_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (ordinary_fence_free : OrdinaryFenceFreeState state) :
    OrdinaryFenceFreeState (loopReady p thread state) := by
  have initializedSig : OrdinaryFenceFreeState (loopInitPrefix state 5) :=
    ordinary_fence_free_of_events_equal state _ (loop_init_frame state 5 (by decide)).2.2.2.2 ordinary_fence_free
  exact ordinary_fence_free_emit_kinds p thread (loopInitPrefix state 5) [_] initializedSig (by
    intro kind member
    have equal:=List.mem_singleton.mp member
    subst kind
    rfl)

#print axioms ordinary_fence_free_parameter_result
#print axioms complete_parameter_ordinary_fence_free
#print axioms ordinary_fence_free_prefill_entry
#print axioms ordinary_fence_free_expect
#print axioms ordinary_fence_free_prefill
#print axioms ordinary_fence_free_loop_ready
end HopperMatmul
