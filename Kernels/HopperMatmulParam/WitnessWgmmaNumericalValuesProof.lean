import Kernels.HopperMatmulParam.WitnessNumericalSequenceProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_wgmma_record_numerical_values
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    let record := matrixWgmmaRecord p profile initial a b pre w thread tile
    record.a = (matrixAnswers p initial a b thread).a tile.val ∧
      record.b = (matrixAnswers p initial a b thread).b tile.val ∧
      record.accumulator = threadMatrixPrefix p a b thread tile.val ∧
      record.result = threadMatrixPrefix p a b thread (tile.val+1) ∧ record.accumulate = true := by
  let numerical := matrixNumericalSequence p profile initial a b pre w thread
  let sequence := matrixWgmmaSequence p profile initial a b pre w thread
  have found := matrix_wgmma_record_found p profile initial a b pre w thread tile
  obtain ⟨index,idEq⟩ := numerical.covers (sequence.id tile) (sequence.point tile) multiplySpec.n
    (matrixWgmmaRecord p profile initial a b pre w thread tile) found (sequence.owner tile)
  have generations := congrArg (matrixWgmmaMatching p profile initial a b pre w).generation idEq
  have indices := ExecutionGraph.WgmmaSourceSequence.same_generation_same_index
    (matrix_wgmma_group_rules p profile initial a b pre w) numerical sequence
    (all_same_warpgroup p thread thread) index tile generations
  subst index
  have actual := (matrix_numerical_item_actual p profile initial a b pre w thread tile).1
  change (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? (numerical.id tile) = _ at actual
  rw [idEq] at actual
  have records := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (Option.some.inj (actual.symm.trans found)))).2
  dsimp only at records
  have facts := (matrix_numerical_item_actual p profile initial a b pre w thread tile).2
  have counter := matrix_numerical_item_counter p profile initial a b pre w thread tile
  unfold MatrixNumericalFacts at facts
  rw [counter,records] at facts
  exact facts

theorem matrix_wgmma_actual_record_numerics
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : WgmmaIssueRecord multiplySpec.n)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? id =
      some (point,⟨multiplySpec.n,record⟩)) :
    ∃ thread : ThreadCoord (geometry p), ∃ tile : Fin p.slices.toNat,
      point.thread = (geometry p).threadId thread ∧
      (matrixWgmmaMatching p profile initial a b pre w).generation id = tile.val ∧
      record = matrixWgmmaRecord p profile initial a b pre w thread tile := by
  obtain ⟨thread,tile,idEq,pointEq⟩ := matrix_wgmma_actual_source p profile initial a b pre w
    id point multiplySpec.n record found
  have actual := matrix_wgmma_record_found p profile initial a b pre w thread tile
  rw [idEq,pointEq] at actual
  have records := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (Option.some.inj (actual.symm.trans found)))).2
  dsimp only at records
  refine ⟨thread,tile,?_,?_,records.symm⟩
  · rw [←pointEq]
    exact (matrixWgmmaSequence p profile initial a b pre w thread).owner tile
  · rw [←idEq]
    exact matrix_wgmma_generation_at p profile initial a b pre w thread tile

#print axioms matrix_wgmma_record_numerical_values
#print axioms matrix_wgmma_actual_record_numerics
end HopperMatmulParam.Witness
