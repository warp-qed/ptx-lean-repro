import Kernels.HopperMatmul.DescriptorBootstrapEarlyControlBaseProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem early_control_parameter_result (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot)
    (early_control : EarlyControlState cut state) :
    EarlyControlState cut (parameterResult p thread state slot value encoded size) := by
  intro event member point kind equal blocked
  rw [equal] at member
  have old : (⟨.program point,kind⟩:Event SymbolicByte)∈state.events := by
    cases kind <;> simp [forbiddenControlKind] at blocked
    all_goals simpa [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write] using member
  exact early_control _ old point kind rfl blocked

theorem complete_parameter_early_control (cut : Nat) (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → EarlyControlState cut (runState p profile thread O count) := by
  intro count bound
  induction count with
  | zero=>simp [EarlyControlState,EarlyControlEvent,forbiddenControlKind,runState,MachineState.run,MachineState.initial]
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq]
    exact early_control_parameter_result cut p thread _ slot value encoded size (ih (by omega))

theorem early_control_prefill_entry (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (early_control : EarlyControlState cut state) :
    EarlyControlState cut (prefillEntry p thread state) := by
  intro event member point kind equal blocked
  rw [equal] at member
  have old : (⟨.program point,kind⟩:Event SymbolicByte)∈state.events := by
    cases kind <;> simp [forbiddenControlKind] at blocked
    all_goals cases flag : producerFlag p thread <;>
      simpa [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
        afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.emitKinds,MachineState.write,MachineState.advance] using member
  exact early_control _ old point kind rfl blocked

theorem early_control_expect (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (early_control : EarlyControlState cut state) :
    EarlyControlState cut (expectResult p thread stage state) := by
  intro event member point kind equal blocked
  rw [equal] at member
  have old : (⟨.program point,kind⟩:Event SymbolicByte)∈state.events := by
    cases kind <;> simp [forbiddenControlKind] at blocked
    all_goals simpa [expectResult,MachineState.advance] using member
  exact early_control _ old point kind rfl blocked

theorem early_control_prefill (cut : Nat) {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p thread O entry final)
    (early_control : EarlyControlState cut entry) : EarlyControlState cut final := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Sig:=early_control_after_tma cut p thread O _ _ _ (early_control_expect cut p thread 0 entry early_control) da0.evaluation
    have b0Sig:=early_control_after_tma cut p thread O _ _ _ a0Sig db0.evaluation
    have a1Sig:=early_control_after_tma cut p thread O _ _ _ (early_control_expect cut p thread 1 b0 b0Sig) da1.evaluation
    exact early_control_after_tma cut p thread O _ _ _ a1Sig db1.evaluation
  · rw [equal];exact early_control

theorem early_control_loop_ready (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (early_control : EarlyControlState cut state) :
    EarlyControlState cut (loopReady p thread state) := by
  have initializedSig : EarlyControlState cut (loopInitPrefix state 5) :=
    early_control_of_events_equal cut state _ (loop_init_frame state 5 (by decide)).2.2.2.2 early_control
  exact early_control_emit_kinds cut p thread (loopInitPrefix state 5) [_] initializedSig (by
    intro kind member
    have equal:=List.mem_singleton.mp member
    subst kind
    intro blocked
    cases blocked)

#print axioms early_control_parameter_result
#print axioms complete_parameter_early_control
#print axioms early_control_prefill_entry
#print axioms early_control_expect
#print axioms early_control_prefill
#print axioms early_control_loop_ready
end HopperMatmul.DescriptorBootstrap
