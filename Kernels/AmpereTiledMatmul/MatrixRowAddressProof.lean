import Kernels.AmpereTiledMatmul.ClassifiedCopyValueProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def actualSharedARow (p : Params) (thread : ThreadCoord (geometry p)) : ByteAddress :=
  ⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate ((sharedARow p thread).setWidth 64)⟩

def actualSharedBRow (p : Params) (thread : ThreadCoord (geometry p)) : ByteAddress :=
  ⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate ((sharedBRow p thread).setWidth 64)⟩

/-- Supplied row addresses come from the actual lane/tile register frame.
Oracle partner addresses are still constrained separately by LdMatrixProtocol. -/
theorem actual_matrix_load_row_addresses (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s loadA loadB : MachineState)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (dA : MachineState.LdMatrixData loadAInstruction) (dB : MachineState.LdMatrixData loadBInstruction)
    (validA : dA.Valid s loadA (geometry p) thread (memory p) O)
    (validB : dB.Valid loadA loadB (geometry p) thread (memory p) O) :
    dA.address=some (actualSharedARow p thread) ∧ dB.address=some (actualSharedBRow p thread) := by
  have pointerA : s.memoryPointer (geometry p) thread loadAInstruction.address=
      .ok ((sharedARow p thread).setWidth 64):=by
    simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,loadAInstruction,
      regs.aRow,pure,Except.pure,bind,Except.bind]
  have rawA : dA.raw=(sharedARow p thread).setWidth 64:=Except.ok.inj (validA.rawPointer.symm.trans pointerA)
  have regsA : LoopRegisters p thread inputs a b counter accumulator loadA:=by
    rw [validA.nextState]
    exact LoopRegisters.after_ldMatrix p thread inputs a b counter accumulator s regs
      loadAInstruction dA load_a_destinations
  have pointerB : loadA.memoryPointer (geometry p) thread loadBInstruction.address=
      .ok ((sharedBRow p thread).setWidth 64):=by
    simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,loadBInstruction,
      regsA.bRow,pure,Except.pure,bind,Except.bind]
  have rawB : dB.raw=(sharedBRow p thread).setWidth 64:=Except.ok.inj (validB.rawPointer.symm.trans pointerB)
  have resolvedA:=validA.addressResolved
  have resolvedB:=validB.addressResolved
  change some (⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate dA.raw⟩ : ByteAddress)=dA.address at resolvedA
  change some (⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate dB.raw⟩ : ByteAddress)=dB.address at resolvedB
  exact ⟨by simpa only [actualSharedARow,rawA] using resolvedA.symm,
    by simpa only [actualSharedBRow,rawB] using resolvedB.symm⟩

#print axioms actual_matrix_load_row_addresses
end AmpereTiledMatmul.Verification
