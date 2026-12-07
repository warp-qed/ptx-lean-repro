import Kernels.HopperMatmulParam.WitnessStageHistory
import Kernels.HopperMatmulParam.WitnessOrderedObjectLogProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_object_clock_spaced
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (first last : Fin p.slices.toNat) (before : first < last) :
    (matrixObjectIteration p profile initial a b pre thread first).clock + 3 <
      (matrixObjectIteration p profile initial a b pre thread last).clock := by
  have size := (matrix_object_log_spec p profile initial a b pre thread).2.1
  have firstBound : first.val < (matrixObjectLog p profile initial a b pre thread).length := by
    rw [size]; exact first.isLt
  have lastBound : last.val < (matrixObjectLog p profile initial a b pre thread).length := by
    rw [size]; exact last.isLt
  exact (matrix_object_log_spaced p profile initial a b pre thread).rel_getElem_of_lt
    firstBound lastBound before

theorem matrix_object_clock_strictMono
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    StrictMono (fun tile => (matrixObjectIteration p profile initial a b pre thread tile).clock) := by
  intro first last before
  change (matrixObjectIteration p profile initial a b pre thread first).clock <
    (matrixObjectIteration p profile initial a b pre thread last).clock
  have spaced := matrix_object_clock_spaced p profile initial a b pre thread first last before
  omega

theorem matrix_object_clock_lower
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    prefillSteps p thread + 7 ≤ (matrixObjectIteration p profile initial a b pre thread tile).clock := by
  apply matrix_object_log_lower p profile initial a b pre thread
  exact List.getElem_mem _

/-- The source's five dispatch instructions follow this iteration's real
compute clock. A successful refill's expect therefore occurs16 clocks after
its OWN wait, not after a guessed parity-matching wait. -/
theorem matrix_refill_clock_of_active
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (inside : tile.val + 2 < p.slices.toNat) :
    matrixRefillClock p profile initial a b pre tile =
      (matrixObjectIteration p profile initial a b pre (coord p 0) tile).clock + 16 := by
  let source := matrixRefillSource p profile initial a b pre tile
  have admission := (kernel_admitted p profile initial).instructions
  have waitClock := selected_iteration_wait_clock source.snapshot source.single admission
  have computedRunning : source.snapshot.computed.final.status = .running :=
    source.snapshot.refillData.source_status.symm.trans source.snapshot.refillRunning
  have computedClock := MachineState.run_instruction_of_running program (geometry p) (coord p 0)
    profile (memory p initial) (matrixOracle p initial a b (coord p 0))
    admission (source.index + source.snapshot.computed.steps) (by
      change (runState p profile initial (coord p 0) _ _).status = .running
      rw [source.snapshot.computeRun.finalRun]
      exact computedRunning)
  change (runState p profile initial (coord p 0) _ _).instruction = _ at computedClock
  rw [source.snapshot.computeRun.finalRun] at computedClock
  have active := matrix_refill_active p profile initial a b pre tile inside
  have dispatchClock :
      (refillDispatch (matrixObjectIteration p profile initial a b pre (coord p 0) tile).counter
        p.slices true source.snapshot.computed.final).instruction =
        source.snapshot.computed.final.instruction + 5 := by
    simp [refillDispatch,active,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,MachineState.advance,MachineState.write]
  change (refillDispatch (matrixObjectIteration p profile initial a b pre (coord p 0) tile).counter
    p.slices true source.snapshot.computed.final).instruction = _
  rw [dispatchClock]
  have actualClock := source.clock
  have single := source.single
  omega

theorem matrix_refill_clock_lower
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (inside : tile.val + 2 < p.slices.toNat) :
    41 ≤ matrixRefillClock p profile initial a b pre tile := by
  rw [matrix_refill_clock_of_active p profile initial a b pre tile inside]
  have lower := matrix_object_clock_lower p profile initial a b pre (coord p 0) tile
  change 25 ≤ (matrixObjectIteration p profile initial a b pre (coord p 0) tile).clock at lower
  omega

#print axioms matrix_object_clock_strictMono
#print axioms matrix_refill_clock_of_active
#print axioms matrix_refill_clock_lower
end HopperMatmulParam.Witness
