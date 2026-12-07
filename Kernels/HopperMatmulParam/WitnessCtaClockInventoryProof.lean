import Kernels.HopperMatmulParam.WitnessSelectedCtaCollectiveLogProof
import Kernels.HopperMatmulParam.WitnessCollectiveIndexProof
import Kernels.HopperMatmulParam.SourceCtaClockProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem output_snapshot_cta_events
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {tid : BitVec 32} {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry : MachineState}
    (snapshot : OutputSnapshot p initial thread tid pointer values entry) (returning : Bool) :
    sourceCtaPoints returning snapshot.final.events = sourceCtaPoints returning entry.events := by
  have address := (output_frame tid pointer entry 9 (by decide)).2.2.2.2
  change sourceCtaPoints returning (exitState p thread snapshot.written).events = _
  rw [source_cta_points_exit,snapshot.trace.source_cta_points returning,address]

/-- Align the actual CTA stream with the EXISTING collective log. Proof
inventory alignment adds no event, matching, schedule or causal edge. -/
theorem matrix_collective_cta_projection
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (returning : Bool) :
    sourceCtaPoints returning ((matrixObserved p profile initial a b pre).execution.finalState thread).events =
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)] ++
        (matrixCollectiveLog p profile initial a b pre thread).map
          (fun iteration => sourceCtaPoint p thread (iteration.2+2)) := by
  let e := matrixObserved p profile initial a b pre
  let chosen := matrixThreadLoop p profile initial a b pre thread
  obtain ⟨entry,rest⟩ := complete_entry p initial profile a b pre thread
    (matrixOracle p initial a b thread) (e.execution.steps thread)
    (matrix_observed_complete p profile initial a b pre thread)
  have readyEq : chosen.entry = entry.ready := chosen.entryRun.symm.trans entry.readyRun
  have readyPC : chosen.entry.pc = 24 := by rw [readyEq]; exact entry.readyPC
  obtain ⟨log,tests,projected,ordered,lower,cta⟩ :=
    selected_loop_cta_collective_log chosen.trace (kernel_admitted p profile initial).instructions readyPC
  let O := matrixOracle p initial a b thread
  obtain ⟨output,exitedRun,exited,query⟩ := original_output_exists p profile initial a b pre thread O
    chosen.final (prefillSteps p thread+6+chosen.count)
    ((matrixAnswers p initial a b thread).result (p.slices.toNat-1))
    chosen.loopRun chosen.outputPC chosen.outputRunning chosen.threadIndex chosen.outputPointer chosen.outputValues
  have finalEq : e.execution.finalState thread = output.final := by
    change runState p profile initial thread O ((matrixExecution p profile initial a b pre).steps thread) = _
    have executed := congrArg (fun steps : Nat => runState p profile initial thread O steps) chosen.stepsEq
    exact executed.trans exitedRun
  have controlProjection : wgmmaControlEvents (e.execution.finalState thread).events =
      [matrixEntryCollectiveEvent p thread] ++
        log.flatMap (fun iteration => [matrixCollectiveEvent p thread iteration.2 0,
          matrixCollectiveEvent p thread iteration.2 1]) := by
    rw [finalEq,output_snapshot_collective_events,projected,readyEq]
    exact congrArg (fun events => events ++ log.flatMap (fun iteration =>
      [matrixCollectiveEvent p thread iteration.2 0,matrixCollectiveEvent p thread iteration.2 1]))
      (collective_entry_projection p profile initial a b pre e thread entry)
  have erased :=
    List.append_cancel_left ((matrix_collective_log_spec p profile initial a b pre thread).2.2.1.symm.trans controlProjection)
  have clocks := collective_projection_identifies_clocks p thread
    (matrixCollectiveLog p profile initial a b pre thread) log erased
  have mapped : (matrixCollectiveLog p profile initial a b pre thread).map
        (fun iteration => sourceCtaPoint p thread (iteration.2+2)) =
      log.map (fun iteration => sourceCtaPoint p thread (iteration.2+2)) := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (List.map (fun clock => sourceCtaPoint p thread (clock+2))) clocks
  rw [mapped,finalEq,output_snapshot_cta_events,cta returning,readyEq]
  exact congrArg (fun events => events ++ log.map (fun iteration => sourceCtaPoint p thread (iteration.2+2)))
    (entry.source_cta_points a b pre (e.execution.steps thread)
      (matrix_observed_complete p profile initial a b pre thread) returning)

noncomputable def matrixCtaClocks
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) : List Nat :=
  [firstBarrierSteps p thread+1] ++
    (matrixCollectiveLog p profile initial a b pre thread).map (fun iteration => iteration.2+2)

theorem matrix_cta_points_projection
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (returning : Bool) :
    sourceCtaPoints returning ((matrixObserved p profile initial a b pre).execution.finalState thread).events =
      (matrixCtaClocks p profile initial a b pre thread).map (sourceCtaPoint p thread) := by
  simpa only [matrixCtaClocks,List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def] using
    matrix_collective_cta_projection p profile initial a b pre thread returning

theorem matrix_cta_clocks_length
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) : (matrixCtaClocks p profile initial a b pre thread).length = 1+p.slices.toNat := by
  simp only [matrixCtaClocks,List.length_append,List.length_cons,List.length_nil,List.length_map]
  rw [(matrix_collective_log_spec p profile initial a b pre thread).2.1]

theorem matrix_cta_clocks_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) : (matrixCtaClocks p profile initial a b pre thread).Pairwise (· < ·) := by
  have ordered := complete_thread_source_cta_points_ordered p profile initial a b pre thread
    ((matrixObserved p profile initial a b pre).execution.oracle thread)
    ((matrixObserved p profile initial a b pre).execution.steps thread)
    (matrix_observed_complete p profile initial a b pre thread)
    (kernel_admitted p profile initial).instructions false
  change (sourceCtaPoints false ((matrixObserved p profile initial a b pre).execution.finalState thread).events).Pairwise _ at ordered
  rw [matrix_cta_points_projection] at ordered
  simpa only [List.pairwise_map,sourceCtaPoint] using ordered

#print axioms matrix_collective_cta_projection
#print axioms matrix_cta_clocks_length
#print axioms matrix_cta_clocks_ordered
end HopperMatmulParam.Witness
