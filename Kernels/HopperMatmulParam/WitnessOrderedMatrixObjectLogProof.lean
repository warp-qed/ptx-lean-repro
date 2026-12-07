import Kernels.HopperMatmulParam.WitnessFullObjectInventoryProof
import Kernels.HopperMatmulParam.WitnessSelectedObjectOrderProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- An ordered inventory of the SAME concrete matrix execution. Source-run
indices prove spacing; they are not an added global inter-thread schedule. -/
theorem matrix_ordered_full_object_inventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    ∃ log : List ObjectIteration,
      SourceIterationTrace p.slices 0 (log.map (fun item => (item.counter,item.clock))) ∧
      log.length = p.slices.toNat ∧
      (∀ item ∈ log, ObjectIterationSource p initial profile thread
        (matrixOracle p initial a b thread) p.slices (producerFlag p thread) item) ∧
      objectEvents ((matrixObserved p profile initial a b pre).execution.finalState thread).events =
        matrixEntryObjectEvents p thread ++ log.flatMap (fun item => item.events p thread) ∧
      log.Pairwise (fun first last => first.clock + 3 < last.clock) ∧
      (∀ item ∈ log, prefillSteps p thread + 7 ≤ item.clock) ∧
      log.Pairwise (fun first last => first.clock + 19 < last.clock) := by
  let chosen := matrixThreadLoop p profile initial a b pre thread
  obtain ⟨log,tests,actual,projected,spaced,lower⟩ :=
    selected_loop_ordered_object_log chosen.trace (kernel_admitted p profile initial).instructions
  let O := matrixOracle p initial a b thread
  obtain ⟨output,exitedRun,exited,query⟩ := original_output_exists p profile initial a b pre thread O
    chosen.final (prefillSteps p thread+6+chosen.count)
    ((matrixAnswers p initial a b thread).result (p.slices.toNat-1))
    chosen.loopRun chosen.outputPC chosen.outputRunning chosen.threadIndex chosen.outputPointer chosen.outputValues
  have finalEq : (matrixObserved p profile initial a b pre).execution.finalState thread = output.final := by
    change runState p profile initial thread O ((matrixExecution p profile initial a b pre).steps thread) = _
    have executed := congrArg (fun steps : Nat => runState p profile initial thread O steps) chosen.stepsEq
    exact executed.trans exitedRun
  refine ⟨log,tests,?_,actual,?_,?_,?_,spaced⟩
  · have size := tests.from_zero_length
    have bound := pre.atLeastTwoSlices
    simpa only [List.length_map,max_eq_right (show 1 ≤ p.slices.toNat by omega)] using size
  · rw [finalEq,output_snapshot_object_events output,projected,
      matrix_entry_original_object_events p profile initial a b pre thread]
  · exact spaced.imp (by intro first last bound; omega)
  · intro item member
    have bound := lower item member
    omega

#print axioms matrix_ordered_full_object_inventory
end HopperMatmulParam.Witness
