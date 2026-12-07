import Kernels.HopperMatmulParam.WitnessIssueSourceNumericalProof
import Kernels.HopperMatmulParam.CurrentCopyInputByteWriterProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_a_input_copy_value
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (thread : ThreadCoord (geometry p)) (counter : BitVec 32) (before : counter.toNat < p.slices.toNat)
    (piece : Fin 8) (site : SourceCopySite) (bound : site.1 < p.slices.toNat)
    (tile : site.1=counter.toNat) (role : site.2.1=0)
    (inside : 2*(((wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) piece).row.val*16+
      (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) piece).column.val)+1) ≤ roleTransferBytes site.2.1) :
    (matrixAnswers p initial a b thread).a counter.toNat piece =
      copyMatrixValue p a b site bound
        ((wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) piece).row.val*16+
          (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) piece).column.val) inside := by
  let position := wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) piece
  have column := position.column.isLt
  have quotient : (position.row.val*16+position.column.val)/16=position.row.val := by omega
  have remainder : (position.row.val*16+position.column.val)%16=position.column.val := by omega
  have value : (matrixAnswers p initial a b thread).a counter.toNat piece =
      a position.row (tileReductionIndex p counter.toNat before position.column) := by
    simp only [matrixAnswers,before,↓reduceDIte,position]
  dsimp only [position] at quotient remainder value
  simpa only [copyMatrixValue,role,↓reduceDIte,tile,quotient,remainder] using value

theorem matrix_b_input_copy_value
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (thread : ThreadCoord (geometry p)) (counter : BitVec 32) (before : counter.toNat < p.slices.toNat)
    (piece : Fin 1) (site : SourceCopySite) (bound : site.1 < p.slices.toNat)
    (tile : site.1=counter.toNat) (role : site.2.1=1)
    (inside : 2*(((wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).column.val*16+
      (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).row.val)+1) ≤ roleTransferBytes site.2.1) :
    (matrixAnswers p initial a b thread).b counter.toNat piece =
      copyMatrixValue p a b site bound
        ((wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).column.val*16+
          (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).row.val) inside := by
  let position := wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece
  have row := position.row.isLt
  have quotient : (position.column.val*16+position.row.val)/16=position.column.val := by omega
  have remainder : (position.column.val*16+position.row.val)%16=position.row.val := by omega
  have value : (matrixAnswers p initial a b thread).b counter.toNat piece =
      b (tileReductionIndex p counter.toNat before position.row) position.column := by
    simp only [matrixAnswers,before,↓reduceDIte,position]
  dsimp only [position] at quotient remainder value
  rw [value]
  simp only [copyMatrixValue,role,show (1:Fin 2)≠0 by decide,↓reduceDIte,tile,quotient,remainder]
  congr 1 <;> apply Fin.ext <;> rfl

#print axioms matrix_a_input_copy_value
#print axioms matrix_b_input_copy_value
end HopperMatmulParam.Witness
