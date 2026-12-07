import Kernels.HopperMatmulParam.WitnessGlobalInputValueProof
import Kernels.HopperMatmulParam.SourceCopyElementValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- The SAME initial-global bytes already selected by the witness Oracle,
named for connecting actual TMA stores to the matrix input specification. -/
def matrixCopyPayload (p : Params) (initial : InitialMemory) (tile : Nat)
    (role : Fin 2) (element : Nat) : EncodedScalar :=
  ⟨2,by decide,fun byte => initial
    ⟨role.val,2*((element/16)*inner p+16*tile+element%16)+byte.val⟩⟩

theorem matrix_prefill_payload_eq (p : Params) (initial : InitialMemory)
    (stage role : Fin 2) (element : Fin (roleElementCount role)) :
    initialPrefillPayload p initial stage role element =
      matrixCopyPayload p initial stage.val role element.val := rfl

theorem matrix_refill_payload_eq
    (p : Params) (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (thread : ThreadCoord (geometry p)) (slice : Nat) (role : Fin 2)
    (element : Fin (roleElementCount role)) :
    (matrixAnswers p initial a b thread).payload slice role element =
      matrixCopyPayload p initial (slice+2) role element.val := rfl

/-- This uses original Pre.inputA/inputB and the existing source element
layout, independently of all memory laws and relation choices. -/
theorem matrix_copy_payload_real_bytes
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (site : SourceCopySite) (bound : site.1 < p.slices.toNat)
    (element : Nat) (inside : 2*(element+1) ≤ roleTransferBytes site.2.1) (byte : Fin 2) :
    (matrixCopyPayload p initial site.1 site.2.1 element).bytes byte =
      realBytes .f16 (copyMatrixValue p a b site bound element inside) byte := by
  rcases site with ⟨tile,role,clock⟩
  fin_cases role
  · have limit : element < 1024 := by simp [roleTransferBytes] at inside;omega
    let row : Fin 64 := ⟨element/16,by omega⟩
    let k : Fin 16 := ⟨element%16,Nat.mod_lt _ (by decide)⟩
    have image := pre_input_a_element_byte p initial a b pre row
      (tileReductionIndex p tile bound k) byte
    simpa [matrixCopyPayload,copyMatrixValue,row,k,tileReductionIndex,Nat.add_assoc] using image
  · have limit : element < 128 := by simp [roleTransferBytes] at inside;omega
    let column : Fin 8 := ⟨element/16,by omega⟩
    let k : Fin 16 := ⟨element%16,Nat.mod_lt _ (by decide)⟩
    have image := pre_input_b_element_byte p initial a b pre
      (tileReductionIndex p tile bound k) column byte
    simpa [matrixCopyPayload,copyMatrixValue,column,k,tileReductionIndex,Nat.add_assoc] using image

#print axioms matrix_prefill_payload_eq
#print axioms matrix_refill_payload_eq
#print axioms matrix_copy_payload_real_bytes
end HopperMatmulParam.Witness
