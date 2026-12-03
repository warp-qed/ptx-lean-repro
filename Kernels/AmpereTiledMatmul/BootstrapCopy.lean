import Kernels.AmpereTiledMatmul.BootstrapControl
import Common.PTX.MemoryAccessRules

namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def zeroPayload (size : Nat) (positive : 0<size) : EncodedScalar :=
  ⟨size,positive,fun _=>.bits 0⟩

def aSource (lane : Fin 32) : BitVec 64 := BitVec.ofNat 64 (4608+16*lane.val)
def bSource (lane : Fin 32) : BitVec 64 := BitVec.ofNat 64 (8192+8*lane.val)
def aDestination (lane : Fin 32) : BitVec 64 := BitVec.ofNat 64 (16*lane.val)
def bDestination (lane : Fin 32) : BitVec 64 := BitVec.ofNat 64 (512+8*lane.val)

theorem concrete_copy_pointers (lane : Fin 32) :
    aCopySource params (thread 1 lane) params.n (inputs 1).k params.a=aSource lane ∧
    bCopySource params (thread 1 lane) params.n (inputs 1).k params.b=bSource lane ∧
    (sharedACopy params (thread 1 lane)).setWidth 64=aDestination lane ∧
    (sharedBCopy params (thread 1 lane)).setWidth 64=bDestination lane := by
  fin_cases lane <;> decide

def copyReadA (lane : Fin 32) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,aSource lane,16,by decide,by
    fin_cases lane <;> decide⟩,fun _=>.bits 0⟩
def copyReadB (lane : Fin 32) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,bSource lane,8,by decide,by
    fin_cases lane <;> decide⟩,fun _=>.bits 0⟩
def copyWriteA (lane : Fin 32) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared ((geometry params).threadId (thread 1 lane)).cta,aDestination lane,16,by decide,by
    fin_cases lane <;> decide⟩,fun _=>.bits 0⟩
def copyWriteB (lane : Fin 32) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared ((geometry params).threadId (thread 1 lane)).cta,bDestination lane,8,by decide,by
    fin_cases lane <;> decide⟩,fun _=>.bits 0⟩

theorem valid_read_a (lane : Fin 32) :
    MachineState.makeMemoryAccess (memory params) ((geometry params).threadId (thread 1 lane))
      .global (aSource lane) (zeroPayload 16 (by decide)) 16=.ok (copyReadA lane) := by
  apply MachineState.makeMemoryAccess_of_valid (memory params)
    ((geometry params).threadId (thread 1 lane)) .global (aSource lane)
    (zeroPayload 16 (by decide)) 16 ⟨.global 0,aSource lane⟩
  · fin_cases lane <;> decide
  · decide
  · fin_cases lane <;> decide
  · fin_cases lane <;> decide
  · intro i
    fin_cases lane <;> fin_cases i <;> decide
  · intro i
    fin_cases lane <;> fin_cases i <;> decide

theorem valid_read_b (lane : Fin 32) :
    MachineState.makeMemoryAccess (memory params) ((geometry params).threadId (thread 1 lane))
      .global (bSource lane) (zeroPayload 8 (by decide)) 8=.ok (copyReadB lane) := by
  apply MachineState.makeMemoryAccess_of_valid (memory params)
    ((geometry params).threadId (thread 1 lane)) .global (bSource lane)
    (zeroPayload 8 (by decide)) 8 ⟨.global 0,bSource lane⟩
  · fin_cases lane <;> decide
  · decide
  · fin_cases lane <;> decide
  · fin_cases lane <;> decide
  · intro i
    fin_cases lane <;> fin_cases i <;> decide
  · intro i
    fin_cases lane <;> fin_cases i <;> decide

theorem valid_write_a (lane : Fin 32) :
    MachineState.makeMemoryAccess (memory params) ((geometry params).threadId (thread 1 lane))
      .sharedCTA (aDestination lane) (zeroPayload 16 (by decide)) 16=.ok (copyWriteA lane) := by
  apply MachineState.makeMemoryAccess_of_valid (memory params)
    ((geometry params).threadId (thread 1 lane)) .sharedCTA (aDestination lane)
    (zeroPayload 16 (by decide)) 16 ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,aDestination lane⟩
  · fin_cases lane <;> decide
  · decide
  · fin_cases lane <;> decide
  · fin_cases lane <;> decide
  · intro i
    fin_cases lane <;> fin_cases i <;> decide
  · intro i
    fin_cases lane <;> fin_cases i <;> decide

theorem valid_write_b (lane : Fin 32) :
    MachineState.makeMemoryAccess (memory params) ((geometry params).threadId (thread 1 lane))
      .sharedCTA (bDestination lane) (zeroPayload 8 (by decide)) 8=.ok (copyWriteB lane) := by
  apply MachineState.makeMemoryAccess_of_valid (memory params)
    ((geometry params).threadId (thread 1 lane)) .sharedCTA (bDestination lane)
    (zeroPayload 8 (by decide)) 8 ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,bDestination lane⟩
  · fin_cases lane <;> decide
  · decide
  · fin_cases lane <;> decide
  · fin_cases lane <;> decide
  · intro i
    fin_cases lane <;> fin_cases i <;> decide
  · intro i
    fin_cases lane <;> fin_cases i <;> decide

#print axioms concrete_copy_pointers
#print axioms valid_read_a
#print axioms valid_read_b
#print axioms valid_write_a
#print axioms valid_write_b
end AmpereTiledMatmul.ParameterDependencyForward
