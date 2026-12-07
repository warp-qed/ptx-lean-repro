import Kernels.HopperMatmulParam.WitnessCollectiveEntryOutputProof
import Kernels.HopperMatmulParam.WitnessObservedExecutionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem output_snapshot_collective_events
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {tid : BitVec 32} {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry : MachineState}
    (snapshot : OutputSnapshot p initial thread tid pointer values entry) :
    wgmmaControlEvents snapshot.final.events = wgmmaControlEvents entry.events := by
  have address := (output_frame tid pointer entry 9 (by decide)).2.2.2.2
  change wgmmaControlEvents (exitState p thread snapshot.written).events = _
  rw [collective_exit_projection,StoreTrace.collective_projection snapshot.trace,address]

theorem matrix_collective_inventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    ∃ log : List SourceIteration,
      SourceIterationTrace p.slices 0 log ∧ log.length = p.slices.toNat ∧
      wgmmaControlEvents ((matrixObserved p profile initial a b pre).execution.finalState thread).events =
        [matrixEntryCollectiveEvent p thread] ++
          log.flatMap (fun iteration => [matrixCollectiveEvent p thread iteration.2 0,
            matrixCollectiveEvent p thread iteration.2 1]) ∧
      log.Pairwise (fun first last => first.2+1 < last.2) ∧
      (∀ iteration ∈ log, prefillSteps p thread+23 ≤ iteration.2) := by
  let e := matrixObserved p profile initial a b pre
  let chosen := matrixThreadLoop p profile initial a b pre thread
  obtain ⟨entry,rest⟩ := complete_entry p initial profile a b pre thread
    (matrixOracle p initial a b thread) (e.execution.steps thread)
    (matrix_observed_complete p profile initial a b pre thread)
  have readyEq : chosen.entry = entry.ready := chosen.entryRun.symm.trans entry.readyRun
  have readyPC : chosen.entry.pc = 24 := by rw [readyEq]; exact entry.readyPC
  obtain ⟨log,tests,projected,ordered,lower⟩ :=
    selected_loop_collective_log chosen.trace (kernel_admitted p profile initial).instructions readyPC
  let O := matrixOracle p initial a b thread
  obtain ⟨output,exitedRun,exited,query⟩ := original_output_exists p profile initial a b pre thread O
    chosen.final (prefillSteps p thread+6+chosen.count)
    ((matrixAnswers p initial a b thread).result (p.slices.toNat-1))
    chosen.loopRun chosen.outputPC chosen.outputRunning chosen.threadIndex chosen.outputPointer chosen.outputValues
  have finalEq : e.execution.finalState thread = output.final := by
    change runState p profile initial thread O ((matrixExecution p profile initial a b pre).steps thread) = _
    have executed := congrArg (fun steps : Nat => runState p profile initial thread O steps) chosen.stepsEq
    exact executed.trans exitedRun
  refine ⟨log,tests,?_,?_,ordered,?_⟩
  · have size := tests.from_zero_length
    have bound := pre.atLeastTwoSlices
    simpa only [max_eq_right (show 1 ≤ p.slices.toNat by omega)] using size
  · rw [finalEq,output_snapshot_collective_events,projected,readyEq]
    exact congrArg (fun events => events ++ log.flatMap (fun iteration =>
      [matrixCollectiveEvent p thread iteration.2 0,matrixCollectiveEvent p thread iteration.2 1]))
      (collective_entry_projection p profile initial a b pre e thread entry)
  · intro iteration member
    simpa only [Nat.add_assoc] using lower iteration member

#print axioms matrix_collective_inventory
end HopperMatmulParam.Witness
