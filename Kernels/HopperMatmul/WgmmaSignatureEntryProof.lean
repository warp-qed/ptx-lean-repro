import Kernels.HopperMatmul.WgmmaSignatureBaseProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem signature_parameter_result (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot)
    (signature : SignatureState state) :
    SignatureState (parameterResult p thread state slot value encoded size) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    simpa [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write] using member
  exact signature _ old point n record rfl

theorem complete_parameter_signature (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → SignatureState (runState p profile thread O count) := by
  intro count bound
  induction count with
  | zero=>simp [SignatureState,WgmmaSignature,runState,MachineState.run,MachineState.initial]
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq]
    exact signature_parameter_result p thread _ slot value encoded size (ih (by omega))

theorem signature_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : SignatureState state) :
    SignatureState (prefillEntry p thread state) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    cases flag : producerFlag p thread <;>
      simpa [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
        afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.emitKinds,MachineState.write,MachineState.advance] using member
  exact signature _ old point n record rfl

theorem signature_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (signature : SignatureState state) :
    SignatureState (expectResult p thread stage state) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    simpa [expectResult,MachineState.advance] using member
  exact signature _ old point n record rfl

theorem signature_prefill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p thread O entry final)
    (signature : SignatureState entry) : SignatureState final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=signature_after_tma p thread O _ _ _ (signature_expect p thread 0 entry signature) da0.evaluation
    have b0Sig:=signature_after_tma p thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=signature_after_tma p thread O _ _ _ (signature_expect p thread 1 b0 b0Sig) da1.evaluation
    exact signature_after_tma p thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact signature

theorem signature_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : SignatureState state) :
    SignatureState (loopReady p thread state) := by
  have initializedSig : SignatureState (loopInitPrefix state 5) :=
    signature_of_events_equal state _ (loop_init_frame state 5 (by decide)).2.2.2.2 signature
  exact signature_emit_kinds p thread (loopInitPrefix state 5) [_] initializedSig (by
    intro kind member
    have equal:=List.mem_singleton.mp member
    subst kind
    rfl)

#print axioms signature_parameter_result
#print axioms complete_parameter_signature
#print axioms signature_prefill_entry
#print axioms signature_expect
#print axioms signature_prefill
#print axioms signature_loop_ready
end HopperMatmul
