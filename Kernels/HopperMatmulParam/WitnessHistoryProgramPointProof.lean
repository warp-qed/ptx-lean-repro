import Kernels.HopperMatmulParam.WitnessObjectProgramClockProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def matrixInitPoint (p : Params) (stage : Fin 2) : ProgramPoint :=
  ⟨(geometry p).threadId (coord p 0),8+stage.val,0,0⟩

noncomputable def matrixArrivalPoint
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) : ProgramPoint :=
  ⟨(geometry p).threadId (coord p 0),matrixTileArrivalClock p profile initial a b pre tile,0,0⟩

noncomputable def matrixWaitPoint
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (lane : Fin 128) (tile : Fin p.slices.toNat) : ProgramPoint :=
  ⟨(geometry p).threadId (coord p lane),matrixWaitClock p profile initial a b pre (coord p lane) tile,0,0⟩

inductive MatrixHistoryPoint
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) : Nat → ProgramPoint → Prop where
  | initialize : MatrixHistoryPoint p profile initial a b pre stage 0 (matrixInitPoint p stage)
  | arrive (phase : Fin (stageTileCount p stage)) :
      MatrixHistoryPoint p profile initial a b pre stage (1+131*phase.val)
        (matrixArrivalPoint p profile initial a b pre (stageTile p stage phase))
  | wait (phase : Fin (stageTileCount p stage)) (lane : Fin 128) :
      MatrixHistoryPoint p profile initial a b pre stage (1+131*phase.val+(3+lane.val))
        (matrixWaitPoint p profile initial a b pre lane (stageTile p stage phase))

theorem matrix_history_program_point
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) (index id : Nat) (point : ProgramPoint)
    (position : (matrixStageHistory p profile initial a b pre stage)[index]? = some id)
    (pointHere : (w.graph (matrixObserved p profile initial a b pre)).programPoint id = some point) :
    MatrixHistoryPoint p profile initial a b pre stage index point := by
  by_cases first : index = 0
  · subst index
    have initialHere : (matrixStageHistory p profile initial a b pre stage)[0]? =
        some (matrixInitId p profile initial a b pre stage) := rfl
    have idEq := Option.some.inj (position.symm.trans initialHere)
    subst id
    have here := matrix_event_id_here p profile initial a b pre _
      (matrix_initializer_event_mem p profile initial a b pre stage) w
    change (w.graph (matrixObserved p profile initial a b pre)).event?
      (matrixInitId p profile initial a b pre stage) = _ at here
    have pointEq : matrixInitPoint p stage = point := by
      simpa [ExecutionGraph.programPoint,here,Event.programPoint,EventOrigin.programPoint,
        matrixInitEvent,matrixInitPoint] using pointHere
    rw [←pointEq]
    exact .initialize
  · have bound := (List.getElem?_eq_some_iff.mp position).1
    obtain ⟨phase,slot,indexEq,lookup⟩ :=
      matrix_history_positive_index p profile initial a b pre stage index (by omega) bound
    have idEq := Option.some.inj (position.symm.trans lookup)
    subst id
    by_cases zero : slot.val = 0
    · have here := matrix_event_id_here p profile initial a b pre _
        (matrix_tile_arrival_event_mem p profile initial a b pre (stageTile p stage phase)) w
      have pointEq : matrixArrivalPoint p profile initial a b pre (stageTile p stage phase) = point := by
        simpa [matrixPhaseSlotId,zero,matrixTileArrivalId,ExecutionGraph.programPoint,here,Event.programPoint,
          EventOrigin.programPoint,matrix_tile_arrival_origin,matrixArrivalPoint] using pointHere
      rw [←pointEq,indexEq,zero,Nat.add_zero]
      exact .arrive phase
    · by_cases one : slot.val = 1
      · have here := matrix_event_id_here p profile initial a b pre _
          (matrix_tile_copy_event_mem p profile initial a b pre (stageTile p stage phase) 0) w
        simp [matrixPhaseSlotId,zero,one,matrixTileCopyId,ExecutionGraph.programPoint,here,
          Event.programPoint,EventOrigin.programPoint,matrix_tile_copy_origin] at pointHere
      · by_cases two : slot.val = 2
        · have here := matrix_event_id_here p profile initial a b pre _
            (matrix_tile_copy_event_mem p profile initial a b pre (stageTile p stage phase) 1) w
          simp [matrixPhaseSlotId,zero,one,two,matrixTileCopyId,ExecutionGraph.programPoint,here,
            Event.programPoint,EventOrigin.programPoint,matrix_tile_copy_origin] at pointHere
        · let lane : Fin 128 := ⟨slot.val-3,by have upper := slot.isLt; omega⟩
          have here := matrix_wait_id_here p profile initial a b pre w (coord p lane) (stageTile p stage phase)
          have pointEq : matrixWaitPoint p profile initial a b pre lane (stageTile p stage phase) = point := by
            simpa [matrixPhaseSlotId,zero,one,two,lane,ExecutionGraph.programPoint,here,Event.programPoint,
              EventOrigin.programPoint,matrixWaitEvent,matrixWaitPoint,matrixWaitClock] using pointHere
          have slotEq : slot.val = 3+lane.val := by dsimp only [lane]; omega
          rw [←pointEq,indexEq,slotEq]
          exact .wait phase lane

#print axioms matrix_history_program_point
end HopperMatmulParam.Witness
