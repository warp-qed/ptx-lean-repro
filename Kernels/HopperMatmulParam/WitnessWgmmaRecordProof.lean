import Kernels.HopperMatmulParam.WitnessWgmmaGenerationProof
import Kernels.HopperMatmulParam.SourceThreadStageLayoutProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def MatrixWgmmaRecordFacts (p : Params) (tile : Fin p.slices.toNat)
    (record : WgmmaIssueRecord multiplySpec.n) : Prop :=
  ∃ counter : BitVec 32, counter.toNat = tile.val ∧
    record.aStorage = .shared (tileDescriptor (aBufferStart (stageIndex counter))) false ∧
    record.bDescriptor = tileDescriptor (bBufferStart (stageIndex counter)) ∧
    record.format = .f16 ∧ record.transposeB = false ∧ record.pc = 39 ∧
    record.negateA = false ∧ record.negateB = false ∧ record.accumulate = true

theorem matrix_wgmma_record_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    ∃ record : WgmmaIssueRecord multiplySpec.n,
      (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue?
        ((matrixWgmmaSequence p profile initial a b pre w thread).id tile) =
          some ((matrixWgmmaSequence p profile initial a b pre w thread).point tile,⟨multiplySpec.n,record⟩) ∧
      MatrixWgmmaRecordFacts p tile record := by
  let e := matrixObserved p profile initial a b pre
  let sequence := matrixWgmmaSequence p profile initial a b pre w thread
  let source := matrixSourceInventory p profile initial a b pre w thread
  obtain ⟨counter,clock,member,rank,pointEq⟩ := matrix_wgmma_sequence_meta p profile initial a b pre w thread tile
  have control := SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (source.actual _ member)
  obtain ⟨start,entry,snapshot,pc,running,cta⟩ := control
  have relation := snapshot.wgmma_cta_clock
  dsimp only [Prod.fst,Prod.snd] at relation cta
  have actualClock : (descriptorPrefix counter snapshot.computed.waited 5).instruction = clock-3 := by omega
  obtain ⟨actualId,actualHere⟩ := compute_actual_issue_graph p profile initial e w
    (kernel_admitted p profile initial) (matrix_observed_complete p profile initial a b pre)
    thread start counter entry snapshot.computed snapshot.computeRun pc running
  have actualPoint := (w.graph e).program_point_of_event actualId _ _
    ((w.graph e).event_of_wgmma_issue actualId _ multiplySpec.n _ actualHere) rfl
  have selectedPoint := (w.graph e).program_point_of_event (sequence.id tile) _ (sequence.point tile)
    ((w.graph e).event_of_wgmma_issue (sequence.id tile) (sequence.point tile)
      (sequence.record tile).1 (sequence.record tile).2 (sequence.found tile)) rfl
  rw [actualClock] at actualPoint actualHere
  rw [pointEq] at selectedPoint
  have same := graph_source_unique_program_points p profile initial a b pre e
    (matrix_observed_complete p profile initial a b pre) w (sequence.id tile) actualId _
    selectedPoint actualPoint
  rw [←same] at actualHere
  refine ⟨snapshot.computed.data.record (descriptorPrefix counter snapshot.computed.waited 5),?_,?_⟩
  · rw [pointEq]
    exact actualHere
  · obtain ⟨aStorage,bDescriptor,format,transpose,accumulate⟩ := snapshot.computed.record_layout
    have inputPC := (snapshot.computed.input_control pc).1
    exact ⟨counter,rank,aStorage,bDescriptor,format,transpose,inputPC,rfl,rfl,accumulate⟩

noncomputable def matrixWgmmaRecord
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    WgmmaIssueRecord multiplySpec.n :=
  Classical.choose (matrix_wgmma_record_exists p profile initial a b pre w thread tile)

theorem matrix_wgmma_record_found
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue?
      ((matrixWgmmaSequence p profile initial a b pre w thread).id tile) =
        some ((matrixWgmmaSequence p profile initial a b pre w thread).point tile,
          ⟨multiplySpec.n,matrixWgmmaRecord p profile initial a b pre w thread tile⟩) :=
  (Classical.choose_spec (matrix_wgmma_record_exists p profile initial a b pre w thread tile)).1

theorem matrix_wgmma_record_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    MatrixWgmmaRecordFacts p tile (matrixWgmmaRecord p profile initial a b pre w thread tile) :=
  (Classical.choose_spec (matrix_wgmma_record_exists p profile initial a b pre w thread tile)).2

#print axioms matrix_wgmma_record_exists
end HopperMatmulParam.Witness
