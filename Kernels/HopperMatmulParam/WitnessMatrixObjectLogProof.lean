import Kernels.HopperMatmulParam.WitnessLoopObjectProof
import Kernels.HopperMatmulParam.WitnessObservedExecutionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem store_trace_object_events
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ}
    {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    objectEvents final.events=objectEvents entry.events := by
  induction trace with
  | empty=>rfl
  | write tail bound access valid ih=>
    change objectEvents (_++[_])=_
    rw [object_events_append]
    simpa only [objectEvents,List.filterMap_cons,List.filterMap_nil,objectEvent?,
      List.append_nil] using ih

theorem output_snapshot_object_events
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {tid : BitVec 32} {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry : MachineState}
    (snapshot : OutputSnapshot p initial thread tid pointer values entry) :
    objectEvents snapshot.final.events=objectEvents entry.events := by
  have address:=(output_frame tid pointer entry 9 (by decide)).2.2.2.2
  have exited : objectEvents snapshot.final.events=objectEvents snapshot.written.events := by
    simp [OutputSnapshot.final,exitState,MachineState.advance,objectEvents,
      List.filterMap_append,objectEvent?]
  rw [exited,store_trace_object_events snapshot.trace,address]

/-- Exhaustive actual object-event log of the SAME named complete candidate.
The prefix is its actual initialized entry, followed by ALL T source blocks.
Final output-address instructions, stores and ret add no opaque-object events. -/
theorem matrix_source_object_log
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    ∃ log : List ObjectIteration,
      SourceIterationTrace p.slices 0 (log.map (fun item=>(item.counter,item.clock))) ∧
      log.length=p.slices.toNat ∧
      (∀ item∈log,ObjectIterationSource p initial profile thread
        (matrixOracle p initial a b thread) p.slices (producerFlag p thread) item) ∧
      objectEvents ((matrixObserved p profile initial a b pre).execution.finalState thread).events=
        objectEvents (matrixThreadLoop p profile initial a b pre thread).entry.events++
          log.flatMap (fun item=>item.events p thread) := by
  let chosen:=matrixThreadLoop p profile initial a b pre thread
  obtain ⟨log,tests,actual,projected⟩:=selected_loop_object_log chosen.trace
  let O:=matrixOracle p initial a b thread
  obtain ⟨output,exitedRun,exited,query⟩:=original_output_exists p profile initial a b pre thread O
    chosen.final (prefillSteps p thread+6+chosen.count)
    ((matrixAnswers p initial a b thread).result (p.slices.toNat-1))
    chosen.loopRun chosen.outputPC chosen.outputRunning chosen.threadIndex chosen.outputPointer chosen.outputValues
  have finalEq : (matrixObserved p profile initial a b pre).execution.finalState thread=output.final := by
    change runState p profile initial thread O ((matrixExecution p profile initial a b pre).steps thread)=_
    have executed:=congrArg (fun steps : Nat=>runState p profile initial thread O steps) chosen.stepsEq
    exact executed.trans exitedRun
  refine ⟨log,tests,?_,actual,?_⟩
  · have size:=tests.from_zero_length
    have lower:=pre.atLeastTwoSlices
    simpa only [List.length_map,max_eq_right (show 1≤p.slices.toNat by omega)] using size
  · rw [finalEq,output_snapshot_object_events output]
    exact projected

#print axioms matrix_source_object_log
end HopperMatmulParam.Witness
