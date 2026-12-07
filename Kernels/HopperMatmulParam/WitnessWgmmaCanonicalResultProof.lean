import Kernels.HopperMatmulParam.WitnessWgmmaNumericalValuesProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_canonical_wgmma_result
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat)
    (element : Fin 4) :
    (matrixWgmmaRecord p profile initial a b pre w thread tile).result element =
      wgmma64Expected (matrixWgmmaGroup p profile initial a b pre w tile).record
        (wgmmaThreadLane ((geometry p).threadId thread)) element := by
  let members := (matrixWgmmaGroup p profile initial a b pre w tile).record
  have ha : ∀ lane piece, (members lane).a piece =
      a (wgmma64A lane piece).row (tileReductionIndex p tile.val tile.isLt (wgmma64A lane piece).column) := by
    intro lane piece
    have value := congrFun (matrix_wgmma_record_numerical_values p profile initial a b pre w (coord p lane) tile).1 piece
    simpa only [members,matrixWgmmaGroup,matrixAnswers,dite_eq_left tile.isLt,coord_lane] using value
  have hb : ∀ lane piece, (members lane).b piece =
      b (tileReductionIndex p tile.val tile.isLt (wgmma64B multiplySpec.n lane piece).row)
        (wgmma64B multiplySpec.n lane piece).column := by
    intro lane piece
    have value := congrFun (matrix_wgmma_record_numerical_values p profile initial a b pre w (coord p lane) tile).2.1 piece
    simpa only [members,matrixWgmmaGroup,matrixAnswers,dite_eq_left tile.isLt,coord_lane] using value
  have hc : ∀ lane piece, (members lane).accumulator piece =
      matrixPrefix p a b (wgmma64C multiplySpec.n lane piece).row
        (wgmma64C multiplySpec.n lane piece).column tile.val := by
    intro lane piece
    have value := congrFun (matrix_wgmma_record_numerical_values p profile initial a b pre w (coord p lane) tile).2.2.1 piece
    simpa only [members,matrixWgmmaGroup,threadMatrixPrefix,coord_lane] using value
  let lane := wgmmaThreadLane ((geometry p).threadId thread)
  have expected := wgmma64Expected_is_product members
    (fun row k => a row (tileReductionIndex p tile.val tile.isLt k))
    (fun k col => b (tileReductionIndex p tile.val tile.isLt k) col)
    (fun row col => matrixPrefix p a b row col tile.val) ha hb hc lane element
  obtain ⟨counter,rank,aStorage,bDescriptor,format,transpose,pc,negA,negB,accumulate⟩ :=
    matrix_wgmma_record_facts p profile initial a b pre w (coord p lane) tile
  have negateA : (members lane).negateA = false := negA
  have negateB : (members lane).negateB = false := negB
  have accumulates : (members lane).accumulate = true := accumulate
  rw [negateA,negateB,accumulates] at expected
  simp only [wgmmaSign,Bool.false_eq_true,↓reduceIte] at expected
  have result := congrFun (matrix_wgmma_record_numerical_values p profile initial a b pre w thread tile).2.2.2.1 element
  change (matrixWgmmaRecord p profile initial a b pre w thread tile).result element =
    wgmma64Expected members lane element
  rw [result,expected]
  simp only [threadMatrixPrefix,matrixPrefix,matrixSlice,dite_eq_left tile.isLt]
  rfl

#print axioms matrix_canonical_wgmma_result
end HopperMatmulParam.Witness
