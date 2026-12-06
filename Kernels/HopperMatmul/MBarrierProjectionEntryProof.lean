import Kernels.HopperMatmul.DescriptorBootstrapOwnedCompletionsProof
import Common.PTX.MBarrierProjectionRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def initializationEvent (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2) (clock : Nat) : Event SymbolicByte:=
  ⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,
    .mbarrier ⟨objectAddress p thread stage,.relaxed,.cta,.initialize .v0 1⟩⟩

theorem parameter_result_mbarrier_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot) :
    mbarrierEvents (parameterResult p thread state slot value encoded size).events=mbarrierEvents state.events:=by
  simp [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    mbarrierEvents_append,mbarrierEvents,Event.mbarrierOnly?]

theorem parameter_prefix_mbarrier_projection (p : Params) (thread : ThreadCoord (geometry p))
    (arguments : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤4 → mbarrierEvents (parameterPrefix p thread arguments count).events=[]:=by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    have below : count<4:=by omega
    simp only [parameterPrefix,below,reduceDIte]
    rw [parameter_result_mbarrier_projection,ih (by omega)]

theorem prefill_entry_mbarrier_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (clock : state.instruction=5) :
    mbarrierEvents (prefillEntry p thread state).events=mbarrierEvents state.events++
      (if producerFlag p thread then [initializationEvent p thread 0 8,initializationEvent p thread 1 9] else []):=by
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
      afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,clock,
      MachineState.emitKinds,MachineState.advance,MachineState.write,
      mbarrierEvents_append,mbarrierEvents,Event.mbarrierOnly?,initializationEvent]

theorem prefill_start_mbarrier_projection (p : Params) (thread : ThreadCoord (geometry p)) :
    mbarrierEvents (Witness.prefillStart p thread).events=
      if producerFlag p thread then [initializationEvent p thread 0 8,initializationEvent p thread 1 9] else []:=by
  change mbarrierEvents (prefillEntry p thread (parameterPrefix p thread (parameterArguments p) 4)).events=_
  rw [prefill_entry_mbarrier_projection p thread _ (by rfl),
    parameter_prefix_mbarrier_projection p thread (parameterArguments p) 4 (by decide),List.nil_append]

theorem expect_mbarrier_projection (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2) (state : MachineState) :
    mbarrierEvents (expectResult p thread stage state).events=mbarrierEvents state.events++
      [⟨.program ⟨(geometry p).threadId thread,state.instruction,0,0⟩,
        .mbarrier ⟨objectAddress p thread stage,.release,.cta,.update (.arrive 1 false 2304 false) none⟩⟩]:=by
  simp [expectResult,MachineState.advance,mbarrierEvents_append,mbarrierEvents,Event.mbarrierOnly?]

/-- Exact full barrier projection of a real initial TMA call, using its
actual descriptor value and actual completion address. -/
theorem TmaTransfer.initial_mbarrier_projection {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    (state next : MachineState) (stage role : Fin 2)
    (transfer : TmaTransfer p thread O (initialTmaSpec stage role) state next)
    (map : TensorMap2D) (known : MachineState.readTensorMap2D O state.query=.ok map) :
    mbarrierEvents next.events=mbarrierEvents state.events++
      [⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*map.elements+1),
        .mbarrier ⟨objectAddress p thread stage,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩]:=by
  obtain ⟨actual,barrier,mapRead,address,events⟩:=MachineState.evalTma2D_mbarrier_projection state next
    (geometry p) thread (memory p) O (initialTmaSpec stage role) transfer.evaluation
  obtain ⟨descriptorAddress,firstDataQuery,pointer,input⟩:=mapRead
  have ordinary:=(MachineState.readTensorMapInput_ordinary_success (memory p)
    ((geometry p).threadId thread) O state.query .generic descriptorAddress actual firstDataQuery
      (by rfl) input).1
  have mapEq:=Except.ok.inj (ordinary.symm.trans known)
  subst actual
  have barrierEq:=Except.ok.inj (address.symm.trans (initial_tma_completion_address p thread state stage role map))
  subst barrier
  exact events

#print axioms parameter_result_mbarrier_projection
#print axioms parameter_prefix_mbarrier_projection
#print axioms prefill_entry_mbarrier_projection
#print axioms prefill_start_mbarrier_projection
#print axioms expect_mbarrier_projection
#print axioms TmaTransfer.initial_mbarrier_projection
end HopperMatmul
