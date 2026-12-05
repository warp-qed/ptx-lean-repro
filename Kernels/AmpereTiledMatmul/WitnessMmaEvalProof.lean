import Kernels.AmpereTiledMatmul.WitnessMatrixPrefixProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

noncomputable def sliceMmaData (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (accumulator : Fin 4 → ℝ) : MachineState.MmaData:=
  ⟨aValues p c slice,bValues p c slice,accumulator,
    partialProduct p c.initial c.a c.b c.pre c.thread c.active (slice.val+1)⟩

theorem chosen_mma_result (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (element : Fin 4) :
    chosenOracle p c tail (22+26*slice.val+element.val)=.scalar (.real .f32
      (partialProduct p c.initial c.a c.b c.pre c.thread c.active (slice.val+1) element)) := by
  have elementBound:=element.isLt
  have answer:=chosen_cycle p c tail slice ⟨22+element.val,by omega⟩
  have index : 26*slice.val+(22+element.val)=22+26*slice.val+element.val:=by omega
  rw [index] at answer
  fin_cases element <;> simpa [cycleAnswer] using answer

/-- Actual packed operand registers and actual scalar accumulator registers
suffice for successful evaluation. Original collective consistency remains a
separate obligation for the whole execution witness. -/
theorem slice_mma_data_valid (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (published : MachineState) (accumulator : Fin 4 → ℝ)
    (query : (loadedMatrices p c slice published).query=22+26*slice.val)
    (accumulators : ∀ i : Fin 4,
      (loadedMatrices p c slice published).registers (49+i.val)=some (.real .f32 (accumulator i))) :
    (sliceMmaData p c slice accumulator).valid (loadedMatrices p c slice published)
      ((sliceMmaData p c slice accumulator).next (loadedMatrices p c slice published)
        (geometry p) c.thread mmaInstruction)
      (geometry p) c.thread (chosenOracle p c tail) mmaInstruction := by
  refine ⟨rfl,by decide,?_,?_,?_,?_,rfl⟩
  · intro i
    have value:=loaded_a_registers p c slice published i
    change ((loadedMatrices p c slice published).operand (geometry p) c.thread
      (.register (loadAInstruction.destination i)) >>= MachineState.packedHalf .f16 2)=
        .ok (aValues p c slice i)
    simp [MachineState.operand,value,MachineState.packedHalf,packedHalfView,FloatFormat.isHalf,
      bind,Except.bind]
  · intro i
    have value:=loaded_b_registers p c slice published i
    change ((loadedMatrices p c slice published).operand (geometry p) c.thread
      (.register (loadBInstruction.destination i)) >>= MachineState.packedHalf .f16 2)=
        .ok (bValues p c slice i)
    simp [MachineState.operand,value,MachineState.packedHalf,packedHalfView,FloatFormat.isHalf,
      bind,Except.bind]
  · intro i
    have value:=accumulators i
    rw [←mma_destination_index] at value
    change ((loadedMatrices p c slice published).operand (geometry p) c.thread
      (.register (mmaInstruction.destination i)) >>= MachineState.real .f32)=.ok (accumulator i)
    simp [MachineState.operand,MachineState.real,value,bind,Except.bind]
  · intro i
    rw [query]
    unfold MachineState.readOracle
    rw [chosen_mma_result p c tail slice i]
    rfl

theorem eval_slice_mma (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (published : MachineState) (accumulator : Fin 4 → ℝ)
    (query : (loadedMatrices p c slice published).query=22+26*slice.val)
    (accumulators : ∀ i : Fin 4,
      (loadedMatrices p c slice published).registers (49+i.val)=some (.real .f32 (accumulator i))) :
    (loadedMatrices p c slice published).evalMma16816 (geometry p) c.thread (chosenOracle p c tail) mmaInstruction=
      .ok ((sliceMmaData p c slice accumulator).next (loadedMatrices p c slice published)
        (geometry p) c.thread mmaInstruction) :=
  MachineState.evalMma16816_of_data _ _ _ _ _ _ _ (slice_mma_data_valid p c tail slice published accumulator query accumulators)

#print axioms chosen_mma_result
#print axioms slice_mma_data_valid
#print axioms eval_slice_mma
end AmpereTiledMatmul.Witness
