import Kernels.HopperMatmulParam.SourceArrivalLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_arrivals_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) :
    sourceArrivals (RealMemory.writeResult (geometry p) thread state access).events=
      sourceArrivals state.events := by
  simp [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance,
    sourceArrivals,sourceArrival?]

theorem StoreTrace.source_arrivals {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    sourceArrivals final.events=sourceArrivals entry.events := by
  induction trace with
  | empty=>rfl
  | write tail bound access valid ih=>
    exact (source_arrivals_write_result p thread _ access).trans ih

theorem source_arrivals_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    sourceArrivals (exitState p thread state).events=sourceArrivals state.events := by
  simp [exitState,MachineState.advance,sourceArrivals,sourceArrival?]

theorem RawExecutionSnapshot.source_arrival_log {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ∃ log : List SourceIteration,SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      sourceArrivals snapshot.output.final.events=
        (if producerFlag p thread then
          [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16] else [])++
        log.flatMap (refillArrivalLog p thread snapshot.entry.tripCount (producerFlag p thread)) := by
  obtain ⟨log,tests,loop⟩:=snapshot.loopTrace.source_arrival_log
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  refine ⟨log,tests,?_⟩
  change sourceArrivals (exitState p thread snapshot.output.written).events=_
  rw [source_arrivals_exit,snapshot.output.trace.source_arrivals,address,loop,
    snapshot.entry.source_arrivals matrixA matrixB pre steps complete]

/-- Complete actual source execution, including output stores and ret,
produces exactly the prefill/refill log. This is not a consistency witness
and does not identify the loaded trip count with Pre's intended parameter. -/
theorem complete_thread_source_arrival_log (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ∃ (tripCount : BitVec 32) (log : List SourceIteration),
      SourceIterationTrace tripCount 0 log ∧
      sourceArrivals (runState p profile initial thread O steps).events=
        (if producerFlag p thread then
          [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16] else [])++
        log.flatMap (refillArrivalLog p thread tripCount (producerFlag p thread)) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread O steps complete
  obtain ⟨log,tests,events⟩:=snapshot.source_arrival_log matrixA matrixB pre complete
  rw [←snapshot.completedRun] at events
  exact ⟨snapshot.entry.tripCount,log,tests,events⟩

theorem complete_nonproducer_has_no_arrivals (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (nonproducer : producerFlag p thread=false) :
    sourceArrivals (runState p profile initial thread O steps).events=[] := by
  obtain ⟨tripCount,log,tests,events⟩:=complete_thread_source_arrival_log p profile initial matrixA matrixB pre thread O steps complete
  rw [events,nonproducer]
  simp [refillArrivalLog]

#print axioms source_arrivals_write_result
#print axioms StoreTrace.source_arrivals
#print axioms source_arrivals_exit
#print axioms RawExecutionSnapshot.source_arrival_log
#print axioms complete_thread_source_arrival_log
#print axioms complete_nonproducer_has_no_arrivals
end HopperMatmulParam
