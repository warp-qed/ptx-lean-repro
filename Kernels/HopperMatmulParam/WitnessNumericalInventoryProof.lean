import Kernels.HopperMatmulParam.WitnessSelectedNumericalLogProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem output_snapshot_wgmma_points
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {tid : BitVec 32} {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry : MachineState}
    (snapshot : OutputSnapshot p initial thread tid pointer values entry) :
    sourceWgmmaPoints snapshot.final.events = sourceWgmmaPoints entry.events := by
  have address := (output_frame tid pointer entry 9 (by decide)).2.2.2.2
  change sourceWgmmaPoints (exitState p thread snapshot.written).events = _
  rw [source_wgmma_points_exit,snapshot.trace.source_wgmma_points,address]

theorem matrix_numerical_inventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    ∃ log : List MatrixNumericalIteration,
      SourceIterationTrace p.slices 0 (log.map (fun item => (item.counter,item.clock))) ∧
      log.length = p.slices.toNat ∧
      sourceWgmmaPoints ((matrixObserved p profile initial a b pre).execution.finalState thread).events =
        log.map (fun item => sourceComputePoint p thread (item.counter,item.clock)) ∧
      log.Pairwise (fun first last => first.clock < last.clock) ∧
      (∀ item ∈ log,
        (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? item.id =
          some (sourceComputePoint p thread (item.counter,item.clock),⟨multiplySpec.n,item.record⟩) ∧
        MatrixNumericalFacts p initial a b thread item) := by
  let e := matrixObserved p profile initial a b pre
  let chosen := matrixThreadLoop p profile initial a b pre thread
  obtain ⟨entry,rest⟩ := complete_entry p initial profile a b pre thread
    (matrixOracle p initial a b thread) (e.execution.steps thread)
    (matrix_observed_complete p profile initial a b pre thread)
  have readyEq : chosen.entry = entry.ready := chosen.entryRun.symm.trans entry.readyRun
  have readyPC : chosen.entry.pc = 24 := by rw [readyEq]; exact entry.readyPC
  have readyRunning : chosen.entry.status = .running := by rw [readyEq]; exact entry.readyRunning
  have registers : ∀ element : Fin 4,chosen.entry.registers (30+element.val) =
      some (.real .f32 (threadMatrixPrefix p a b thread (0:BitVec 32).toNat element)) := by
    intro element
    rw [readyEq]
    exact entry.readyAccumulator element
  obtain ⟨log,tests,projected,ordered,lower,actual⟩ :=
    selected_loop_numerical_log p profile initial a b pre w thread chosen.trace readyPC readyRunning
      (by have lower := pre.atLeastTwoSlices; change 0 < p.slices.toNat; omega) registers
  have header : sourceWgmmaPoints chosen.entry.events = [] := by
    rw [readyEq]
    exact entry.source_wgmma_points a b pre (e.execution.steps thread)
      (matrix_observed_complete p profile initial a b pre thread)
  let O := matrixOracle p initial a b thread
  obtain ⟨output,exitedRun,exited,query⟩ := original_output_exists p profile initial a b pre thread O
    chosen.final (prefillSteps p thread+6+chosen.count)
    ((matrixAnswers p initial a b thread).result (p.slices.toNat-1))
    chosen.loopRun chosen.outputPC chosen.outputRunning chosen.threadIndex chosen.outputPointer chosen.outputValues
  have finalEq : e.execution.finalState thread = output.final := by
    change runState p profile initial thread O ((matrixExecution p profile initial a b pre).steps thread) = _
    have executed := congrArg (fun steps : Nat => runState p profile initial thread O steps) chosen.stepsEq
    exact executed.trans exitedRun
  refine ⟨log,tests,?_,?_,ordered,actual⟩
  · have size := tests.from_zero_length
    have bound := pre.atLeastTwoSlices
    simpa only [List.length_map,max_eq_right (show 1 ≤ p.slices.toNat by omega)] using size
  · rw [finalEq,output_snapshot_wgmma_points,projected,header,List.nil_append]

#print axioms matrix_numerical_inventory
end HopperMatmulParam.Witness
