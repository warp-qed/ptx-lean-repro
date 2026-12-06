import Kernels.HopperMatmul.RawExecutionProof
import Common.PTX.TmaAsyncSlotInventoryRules
import Common.PTX.WgmmaAsyncSlotRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_slot_identity_parameter_result (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot)
    (property : StateSourceSlotIdentity ((geometry p).threadId thread) state) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (parameterResult p thread state slot value encoded size):=by
  let kind : EventKind SymbolicByte:=.memory
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (parameterAccess p slot encoded size),none⟩
  have emitted:=MachineState.emit_one_source_slot_identity state (geometry p) thread kind property (by intro use bad;dsimp only [kind] at bad;cases bad) (by intro record bad;dsimp only [kind] at bad;cases bad)
  exact state_source_slot_identity_of_events_equal ((geometry p).threadId thread)
    ((state.emitKinds (geometry p) thread [kind]).advance) _ rfl (Nat.le_refl _) emitted

theorem complete_parameter_source_slot_identity (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → StateSourceSlotIdentity ((geometry p).threadId thread) (runState p profile thread O count):=by
  intro count bound
  induction count with
  | zero=>exact MachineState.initial_source_slot_identity (geometry p) thread
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq]
    exact source_slot_identity_parameter_result p thread _ slot value encoded size (ih (by omega))

theorem source_slot_identity_init (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : StateSourceSlotIdentity ((geometry p).threadId thread) state) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (initResult p thread stage state):=by
  let kind : EventKind SymbolicByte:=.mbarrier ⟨objectAddress p thread stage,.relaxed,.cta,.initialize .v0 1⟩
  have emitted:=MachineState.emit_one_source_slot_identity state (geometry p) thread kind property (by intro use bad;dsimp only [kind] at bad;cases bad) (by intro record bad;dsimp only [kind] at bad;cases bad)
  exact state_source_slot_identity_of_events_equal ((geometry p).threadId thread)
    ((state.emitKinds (geometry p) thread [kind]).advance) _ rfl (Nat.le_refl _) emitted

theorem source_slot_identity_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : StateSourceSlotIdentity ((geometry p).threadId thread) state) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (expectResult p thread stage state):=by
  let kind : EventKind SymbolicByte:=.mbarrier
    ⟨objectAddress p thread stage,.release,.cta,.update (.arrive 1 false 2304 false) none⟩
  have emitted:=MachineState.emit_one_source_slot_identity state (geometry p) thread kind property (by intro use bad;dsimp only [kind] at bad;cases bad) (by intro record bad;dsimp only [kind] at bad;cases bad)
  exact state_source_slot_identity_of_events_equal ((geometry p).threadId thread)
    ((state.emitKinds (geometry p) thread [kind]).advance) _ rfl (Nat.le_refl _) emitted


theorem source_slot_identity_header (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateSourceSlotIdentity ((geometry p).threadId thread) state) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (afterProducerGuard p thread state):=by
  apply state_source_slot_identity_of_events_equal _ state _ _ _ property
  · cases flag : producerFlag p thread <;>
      simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.advance,MachineState.write]
  · cases flag : producerFlag p thread <;>
      simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
        MachineState.advance,MachineState.write] <;> omega

theorem source_slot_identity_published_init (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateSourceSlotIdentity ((geometry p).threadId thread) state) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (publishedInit p thread state):=by
  have header:=source_slot_identity_header p thread state property
  have first:=source_slot_identity_init p thread 0 _ header
  have second:=source_slot_identity_init p thread 1 _ first
  change StateSourceSlotIdentity _ (initialized p thread state) at second
  let kind : EventKind SymbolicByte:=.proxyFence (asyncProxyFence .sharedCTA ((geometry p).threadId thread))
  have emitted:=MachineState.emit_one_source_slot_identity (initialized p thread state) (geometry p) thread kind second
    (by intro use bad;dsimp only [kind] at bad;cases bad) (by intro record bad;dsimp only [kind] at bad;cases bad)
  exact state_source_slot_identity_of_events_equal ((geometry p).threadId thread)
    (((initialized p thread state).emitKinds (geometry p) thread [kind]).advance) _
    rfl (Nat.le_refl _) emitted

theorem source_slot_identity_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateSourceSlotIdentity ((geometry p).threadId thread) state) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (prefillEntry p thread state):=by
  have first : StateSourceSlotIdentity ((geometry p).threadId thread) (firstBarrierState p thread state):=by
    cases flag : producerFlag p thread
    · simpa only [firstBarrierState,flag,Bool.false_eq_true,reduceIte] using source_slot_identity_header p thread state property
    · simpa only [firstBarrierState,flag,reduceIte] using source_slot_identity_published_init p thread state property
  have barrier:=MachineState.emit_two_source_slot_identity (firstBarrierState p thread state)
    (geometry p) thread (.barrierArrive ⟨0,none,true⟩) (.barrierReturn ⟨0,none,true⟩)
    first (by intro use bad;cases bad) (by intro record;constructor <;> intro bad <;> cases bad)
  change StateSourceSlotIdentity _ (afterFirstBarrier p thread state) at barrier
  apply state_source_slot_identity_of_events_equal _ (afterFirstBarrier p thread state) _ _ _ barrier
  · cases flag : producerFlag p thread <;> simp [prefillEntry,flag,MachineState.advance]
  · cases flag : producerFlag p thread <;> simp [prefillEntry,flag,MachineState.advance]

theorem source_slot_identity_prefill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p thread O entry final)
    (property : StateSourceSlotIdentity ((geometry p).threadId thread) entry) :
    StateSourceSlotIdentity ((geometry p).threadId thread) final:=by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Identity:=MachineState.source_slot_identity_after_tma _ _ (geometry p) thread (memory p) O _
      (source_slot_identity_expect p thread 0 entry property) da0.evaluation
    have b0Identity:=MachineState.source_slot_identity_after_tma _ _ (geometry p) thread (memory p) O _ a0Identity db0.evaluation
    have a1Identity:=MachineState.source_slot_identity_after_tma _ _ (geometry p) thread (memory p) O _
      (source_slot_identity_expect p thread 1 b0 b0Identity) da1.evaluation
    exact MachineState.source_slot_identity_after_tma _ _ (geometry p) thread (memory p) O _ a1Identity db1.evaluation
  · rw [equal];exact property

theorem source_slot_identity_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateSourceSlotIdentity ((geometry p).threadId thread) state) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (loopReady p thread state):=by
  have frame:=loop_init_frame state 5 (by decide)
  have prefixIdentity:=state_source_slot_identity_of_events_equal ((geometry p).threadId thread)
    state (loopInitPrefix state 5) frame.2.2.2.2 (by rw [frame.2.2.2.1];omega) property
  exact MachineState.emit_one_source_slot_identity _ (geometry p) thread
    (.wgmmaControl ⟨(loopInitPrefix state 5).pc,.fence⟩) prefixIdentity (by intro use bad;cases bad) (by intro record bad;cases bad)

theorem complete_entry_source_slot_identity (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    StateSourceSlotIdentity ((geometry p).threadId thread)
      (runState p profile thread O (prefillSteps p thread+6)):=by
  obtain ⟨snapshot,_⟩:=complete_entry p profile thread O steps complete
  rw [snapshot.readyRun]
  exact source_slot_identity_loop_ready p thread _ (source_slot_identity_prefill snapshot.prefillData
    (source_slot_identity_prefill_entry p thread _ (complete_parameter_source_slot_identity p profile thread O steps complete 4 (by decide))))

#print axioms source_slot_identity_header
#print axioms source_slot_identity_published_init
#print axioms source_slot_identity_prefill_entry
#print axioms source_slot_identity_prefill
#print axioms source_slot_identity_loop_ready
#print axioms complete_entry_source_slot_identity
#print axioms source_slot_identity_parameter_result
#print axioms complete_parameter_source_slot_identity
#print axioms source_slot_identity_init
#print axioms source_slot_identity_expect
end HopperMatmul
