import Kernels.HopperMatmulParam.WitnessHistoryProgramPointProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_history_point_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) (i j : Nat) (first last : ProgramPoint)
    (firstShape : MatrixHistoryPoint p profile initial a b pre stage i first)
    (lastShape : MatrixHistoryPoint p profile initial a b pre stage j last)
    (before : first.before last) : i < j := by
  have firstZero : first.phase = 0 := by cases firstShape <;> rfl
  have lastZero : last.phase = 0 := by cases lastShape <;> rfl
  have clocks : first.instruction < last.instruction := by
    have relation := before.2
    rw [firstZero,lastZero] at relation
    omega
  have owners := before.1
  cases firstShape with
  | «initialize» =>
    cases lastShape with
    | «initialize» => exact False.elim (Nat.lt_irrefl _ clocks)
    | arrive phase => omega
    | wait phase lane => omega
  | arrive firstPhase =>
    cases lastShape with
    | «initialize» =>
      have lower := matrix_tile_arrival_clock_lower p profile initial a b pre (stageTile p stage firstPhase)
      have upper := stage.isLt
      change matrixTileArrivalClock p profile initial a b pre (stageTile p stage firstPhase) < 8+stage.val at clocks
      omega
    | arrive lastPhase =>
      by_contra no
      have phases : lastPhase.val ≤ firstPhase.val := by omega
      have tiles : stageTile p stage lastPhase ≤ stageTile p stage firstPhase := by
        change 2*lastPhase.val+stage.val ≤ 2*firstPhase.val+stage.val
        omega
      have reverse := (matrix_tile_arrival_clock_strictMono p profile initial a b pre).monotone tiles
      change matrixTileArrivalClock p profile initial a b pre (stageTile p stage firstPhase) <
        matrixTileArrivalClock p profile initial a b pre (stageTile p stage lastPhase) at clocks
      omega
    | wait lastPhase lane =>
      have threadEq := (geometry p).threadId_injective owners
      have laneEq := congrArg (fun thread : ThreadCoord (geometry p) => thread.localThread.x) threadEq
      change (0:Fin 128) = lane at laneEq
      subst lane
      by_contra no
      have phases : lastPhase.val < firstPhase.val := by omega
      have tiles : (stageTile p stage lastPhase).val+2 ≤ (stageTile p stage firstPhase).val := by
        change 2*lastPhase.val+stage.val+2 ≤ 2*firstPhase.val+stage.val
        omega
      have reverse := matrix_wait_before_later_arrival p profile initial a b pre _ _ tiles
      change matrixTileArrivalClock p profile initial a b pre (stageTile p stage firstPhase) <
        matrixWaitClock p profile initial a b pre (coord p 0) (stageTile p stage lastPhase) at clocks
      omega
  | wait firstPhase firstLane =>
    cases lastShape with
    | «initialize» =>
      have threadEq := (geometry p).threadId_injective owners
      have laneEq := congrArg (fun thread : ThreadCoord (geometry p) => thread.localThread.x) threadEq
      change firstLane = (0:Fin 128) at laneEq
      subst firstLane
      have lower := matrix_object_clock_lower p profile initial a b pre (coord p 0) (stageTile p stage firstPhase)
      change 25 ≤ matrixWaitClock p profile initial a b pre (coord p 0) (stageTile p stage firstPhase) at lower
      change matrixWaitClock p profile initial a b pre (coord p 0) (stageTile p stage firstPhase) < 8+stage.val at clocks
      have upper := stage.isLt
      omega
    | arrive lastPhase =>
      have threadEq := (geometry p).threadId_injective owners
      have laneEq := congrArg (fun thread : ThreadCoord (geometry p) => thread.localThread.x) threadEq
      change firstLane = (0:Fin 128) at laneEq
      subst firstLane
      by_contra no
      have phases : lastPhase.val ≤ firstPhase.val := by omega
      have tiles : stageTile p stage lastPhase ≤ stageTile p stage firstPhase := by
        change 2*lastPhase.val+stage.val ≤ 2*firstPhase.val+stage.val
        omega
      have firstOrder := matrix_tile_arrival_before_wait p profile initial a b pre (stageTile p stage lastPhase)
      have secondOrder := matrix_wait_clock_mono p profile initial a b pre (coord p 0) _ _ tiles
      change matrixWaitClock p profile initial a b pre (coord p 0) (stageTile p stage firstPhase) <
        matrixTileArrivalClock p profile initial a b pre (stageTile p stage lastPhase) at clocks
      omega
    | wait lastPhase lastLane =>
      have threadEq := (geometry p).threadId_injective owners
      have laneEq := congrArg (fun thread : ThreadCoord (geometry p) => thread.localThread.x) threadEq
      change firstLane = lastLane at laneEq
      subst lastLane
      by_contra no
      have phases : lastPhase.val ≤ firstPhase.val := by omega
      have tiles : stageTile p stage lastPhase ≤ stageTile p stage firstPhase := by
        change 2*lastPhase.val+stage.val ≤ 2*firstPhase.val+stage.val
        omega
      have reverse := matrix_wait_clock_mono p profile initial a b pre (coord p firstLane) _ _ tiles
      change matrixWaitClock p profile initial a b pre (coord p firstLane) (stageTile p stage firstPhase) <
        matrixWaitClock p profile initial a b pre (coord p firstLane) (stageTile p stage lastPhase) at clocks
      omega

theorem matrix_matching_program_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (object : PhysicalByte) (i j first last : Nat)
    (firstPosition : ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre) object i first)
    (lastPosition : ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre) object j last)
    (before : (w.graph (matrixObserved p profile initial a b pre)).po first last) : i < j := by
  obtain ⟨firstStage,objectEq,firstHere⟩ :=
    matrix_matching_position_stage p profile initial a b pre object i first firstPosition
  obtain ⟨lastStage,otherObjectEq,lastHere⟩ :=
    matrix_matching_position_stage p profile initial a b pre object j last lastPosition
  have stages := stage_object_injective (objectEq.symm.trans otherObjectEq)
  subst lastStage
  obtain ⟨firstPoint,lastPoint,firstPointHere,lastPointHere,ordered⟩ := before
  exact matrix_history_point_order p profile initial a b pre firstStage i j firstPoint lastPoint
    (matrix_history_program_point p profile initial a b pre w firstStage i first firstPoint firstHere firstPointHere)
    (matrix_history_program_point p profile initial a b pre w firstStage j last lastPoint lastHere lastPointHere)
    ordered

#print axioms matrix_matching_program_order
end HopperMatmulParam.Witness
