import Kernels.HopperMatmul.MBarrierProjectionEntryProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticThreadArrivalEvent (thread : ThreadCoord (geometry params)) (stage : Fin 2) : Event SymbolicByte:=
  ⟨.program ⟨(geometry params).threadId thread,13+3*stage.val,0,0⟩,
    .mbarrier ⟨objectAddress params thread stage,.release,.cta,.update (.arrive 1 false 2304 false) none⟩⟩

def diagnosticThreadCompleteEvent (thread : ThreadCoord (geometry params)) (stage role : Fin 2) : Event SymbolicByte:=
  ⟨.asynchronous ((geometry params).threadId thread) (diagnosticCopyClock stage role) 0 (2*elementCount role+1),
    .mbarrier ⟨objectAddress params thread stage,.release,.cluster,
      .update (.completeTx (diagnosticTransferBytes role)) none⟩⟩

def diagnosticMBarrierPrefix (thread : ThreadCoord (geometry params)) : List (Event SymbolicByte):=
  [initializationEvent params thread 0 8,initializationEvent params thread 1 9,
   diagnosticThreadArrivalEvent thread 0,
   diagnosticThreadCompleteEvent thread 0 0,diagnosticThreadCompleteEvent thread 0 1,
   diagnosticThreadArrivalEvent thread 1,
   diagnosticThreadCompleteEvent thread 1 0,diagnosticThreadCompleteEvent thread 1 1]

/-- Exact projection, not just presence of selected endpoints: the existing
real four-transfer prefill has exactly these eight mbarrier records. List
order here records source provenance, not cross-thread memory causality. -/
theorem AlternativePrefillTrace.mbarrier_projection {profile : MachineProfile}
    {thread : ThreadCoord (geometry params)} {tail : Oracle}
    (trace : AlternativePrefillTrace profile thread tail) (producer : producerFlag params thread=true) :
    mbarrierEvents trace.final.events=diagnosticMBarrierPrefix thread:=by
  have known (stage role : Fin 2) :
      MachineState.readTensorMap2D (alternativePrefillOracle tail) (trace.source stage role).query=
        .ok (alternativeMap role):=by
    rw [trace.source_query]
    simp only [MachineState.readTensorMap2D,alternative_prefill_map]
  have a0:=trace.dataA0.initial_mbarrier_projection _ _ 0 0 (alternativeMap 0) (known 0 0)
  have b0:=trace.dataB0.initial_mbarrier_projection _ _ 0 1 (alternativeMap 1) (known 0 1)
  have a1:=trace.dataA1.initial_mbarrier_projection _ _ 1 0 (alternativeMap 0) (known 1 0)
  have b1:=trace.dataB1.initial_mbarrier_projection _ _ 1 1 (alternativeMap 1) (known 1 1)
  have startClock : (Witness.prefillStart params thread).instruction=13:=by
    have clock:=trace.clockA0
    change (Witness.prefillStart params thread).instruction+1=14 at clock
    omega
  have middleClock : trace.b0.instruction=16:=by
    have clock:=trace.clockA1
    change trace.b0.instruction+1=17 at clock
    omega
  rw [b1,a1,expect_mbarrier_projection,b0,a0,expect_mbarrier_projection,
    prefill_start_mbarrier_projection]
  simp only [producer,reduceIte,startClock,middleClock,trace.clockA0,trace.clockB0,trace.clockA1,trace.clockB1,
    alternative_elements,alternative_transfer_bytes]
  rfl

#print axioms AlternativePrefillTrace.mbarrier_projection
end HopperMatmul.DescriptorBootstrap
