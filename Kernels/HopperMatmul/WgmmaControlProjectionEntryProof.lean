import Kernels.HopperMatmul.SourceWgmmaEntryProof
import Kernels.HopperMatmul.InitializationFenceEventsProof
import Common.PTX.WgmmaControlProjectionRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem parameter_result_wgmma_control_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot) :
    wgmmaControlEvents (parameterResult p thread state slot value encoded size).events=wgmmaControlEvents state.events:=by
  simp [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    wgmmaControlEvents_append,wgmmaControlEvents,Event.wgmmaControlOnly?]

theorem parameter_prefix_wgmma_control_projection (p : Params) (thread : ThreadCoord (geometry p))
    (arguments : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤4 → wgmmaControlEvents (parameterPrefix p thread arguments count).events=[]:=by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    have below : count<4:=by omega
    simp only [parameterPrefix,below,reduceDIte]
    rw [parameter_result_wgmma_control_projection,ih (by omega)]

theorem prefill_entry_wgmma_control_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    wgmmaControlEvents (prefillEntry p thread state).events=wgmmaControlEvents state.events:=by
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
      afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.advance,MachineState.write,
      wgmmaControlEvents_append,wgmmaControlEvents,Event.wgmmaControlOnly?]

theorem expect_wgmma_control_projection (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2) (state : MachineState) :
    wgmmaControlEvents (expectResult p thread stage state).events=wgmmaControlEvents state.events:=by
  simp [expectResult,MachineState.advance,wgmmaControlEvents_append,wgmmaControlEvents,Event.wgmmaControlOnly?]

theorem TmaTransfer.wgmma_control_projection {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {spec : Tma2DInstruction} {state next : MachineState}
    (transfer : TmaTransfer p thread O spec state next) :
    wgmmaControlEvents next.events=wgmmaControlEvents state.events:=
  MachineState.evalTma2D_wgmma_control_projection state next (geometry p) thread (memory p) O spec transfer.evaluation

theorem PrefillData.wgmma_control_projection {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {entry final : MachineState} (data : PrefillData p thread O entry final) :
    wgmmaControlEvents final.events=wgmmaControlEvents entry.events:=by
  rcases data with ⟨active,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨inactive,equal⟩
  · rw [db1.wgmma_control_projection,da1.wgmma_control_projection,expect_wgmma_control_projection,
      db0.wgmma_control_projection,da0.wgmma_control_projection,expect_wgmma_control_projection]
  · rw [equal]

theorem loop_ready_wgmma_control_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    wgmmaControlEvents (loopReady p thread state).events=wgmmaControlEvents state.events++
      [initializationFenceEvent p thread state]:=by
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  simp [loopReady,MachineState.emitKinds,MachineState.advance,wgmmaControlEvents,Event.wgmmaControlOnly?,
    initializationFenceEvent,initializationFencePoint,frame]

theorem complete_parameter_wgmma_control_projection (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → wgmmaControlEvents (runState p profile thread O count).events=[]:=by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq,parameter_result_wgmma_control_projection,ih (by omega)]

theorem EntrySnapshot.wgmma_control_projection {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} (snapshot : EntrySnapshot p profile thread O)
    (steps : Nat) (complete : (runState p profile thread O steps).status=.exited) :
    wgmmaControlEvents snapshot.ready.events=[initializationFenceEvent p thread snapshot.prefill]:=by
  rw [EntrySnapshot.ready,loop_ready_wgmma_control_projection,snapshot.prefillData.wgmma_control_projection,
    prefill_entry_wgmma_control_projection,
    complete_parameter_wgmma_control_projection p profile thread O steps complete 4 (by decide),List.nil_append]

#print axioms parameter_result_wgmma_control_projection
#print axioms parameter_prefix_wgmma_control_projection
#print axioms prefill_entry_wgmma_control_projection
#print axioms expect_wgmma_control_projection
#print axioms TmaTransfer.wgmma_control_projection
#print axioms PrefillData.wgmma_control_projection
#print axioms loop_ready_wgmma_control_projection
#print axioms complete_parameter_wgmma_control_projection
#print axioms EntrySnapshot.wgmma_control_projection
end HopperMatmul
