import Kernels.AmpereTiledMatmul.BootstrapPublication
import Kernels.AmpereTiledMatmul.MatrixLoadProof
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def rowA (lane : Fin 32) : BitVec 64 := BitVec.ofNat 64 (2*aRowOffset lane)
def rowB (lane : Fin 32) : BitVec 64 := BitVec.ofNat 64 (512+2*bRowOffset lane)

theorem concrete_rows (lane : Fin 32) :
    (sharedARow params (thread 1 lane)).setWidth 64=rowA lane ∧
    (sharedBRow params (thread 1 lane)).setWidth 64=rowB lane ∧
    ((geometry params).threadId (thread 1 lane)).lane=lane := by
  fin_cases lane <;> decide

def selectA (lane : Fin 32) (i : Fin 8) : LdMatrixSelection :=
  ldMatrixSelection .four false lane ⟨i.val/2,by change i.val/2 < 4; omega⟩ ⟨i.val%2,by omega⟩
def selectB (lane : Fin 32) (i : Fin 4) : LdMatrixSelection :=
  ldMatrixSelection .two false lane ⟨i.val/2,by change i.val/2 < 2; omega⟩ ⟨i.val%2,by omega⟩
def matrixPointerA (lane : Fin 32) (i : Fin 8) : BitVec 64 :=
  rowA (selectA lane i).addressLane+BitVec.ofNat 64 (2*(selectA lane i).column.val)
def matrixPointerB (lane : Fin 32) (i : Fin 4) : BitVec 64 :=
  rowB (selectB lane i).addressLane+BitVec.ofNat 64 (2*(selectB lane i).column.val)

noncomputable def halfZero : EncodedScalar :=
  ⟨2,by decide,realBytes .f16 0⟩

noncomputable def matrixAccessA (lane : Fin 32) (i : Fin 8) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared ((geometry params).threadId (thread 1 lane)).cta,matrixPointerA lane i,2,by decide,by
    fin_cases lane <;> fin_cases i <;> decide⟩,halfZero.bytes⟩
noncomputable def matrixAccessB (lane : Fin 32) (i : Fin 4) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared ((geometry params).threadId (thread 1 lane)).cta,matrixPointerB lane i,2,by decide,by
    fin_cases lane <;> fin_cases i <;> decide⟩,halfZero.bytes⟩

theorem valid_matrix_access_a (lane : Fin 32) (i : Fin 8) :
    MachineState.makeMemoryAccess (memory params) ((geometry params).threadId (thread 1 lane))
      .sharedCTA (matrixPointerA lane i) halfZero 2=.ok (matrixAccessA lane i) := by
  apply MachineState.makeMemoryAccess_of_valid (memory params)
    ((geometry params).threadId (thread 1 lane)) .sharedCTA (matrixPointerA lane i)
    halfZero 2 ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,matrixPointerA lane i⟩
  · fin_cases lane <;> fin_cases i <;> decide
  · decide
  · fin_cases lane <;> fin_cases i <;> decide
  · fin_cases lane <;> fin_cases i <;> decide
  · intro byte
    fin_cases lane <;> fin_cases i <;> fin_cases byte <;> decide
  · intro byte
    fin_cases lane <;> fin_cases i <;> fin_cases byte <;> decide

theorem valid_matrix_access_b (lane : Fin 32) (i : Fin 4) :
    MachineState.makeMemoryAccess (memory params) ((geometry params).threadId (thread 1 lane))
      .sharedCTA (matrixPointerB lane i) halfZero 2=.ok (matrixAccessB lane i) := by
  apply MachineState.makeMemoryAccess_of_valid (memory params)
    ((geometry params).threadId (thread 1 lane)) .sharedCTA (matrixPointerB lane i)
    halfZero 2 ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,matrixPointerB lane i⟩
  · fin_cases lane <;> fin_cases i <;> decide
  · decide
  · fin_cases lane <;> fin_cases i <;> decide
  · fin_cases lane <;> fin_cases i <;> decide
  · intro byte
    fin_cases lane <;> fin_cases i <;> fin_cases byte <;> decide
  · intro byte
    fin_cases lane <;> fin_cases i <;> fin_cases byte <;> decide

theorem row_a_header (lane : Fin 32) :
    (rowA lane).toNat%16=0 := by fin_cases lane <;> decide

theorem row_b_header (lane : Fin 32) (supplier : lane.val<16) :
    (rowB lane).toNat%16=0 := by
  fin_cases lane <;> first | decide | omega

#print axioms concrete_rows
#print axioms valid_matrix_access_a
#print axioms valid_matrix_access_b
#print axioms row_a_header
#print axioms row_b_header
end AmpereTiledMatmul.ParameterDependencyForward
