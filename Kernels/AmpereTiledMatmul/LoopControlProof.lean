import Common.Proof.Execution.State.MatrixRegisterFrameRules
import Kernels.AmpereTiledMatmul.LoopTailProof

namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The actual control state at a K-iteration boundary. inputs are the six
typed values read by this execution, not asserted equal to the specification.
Matrix values enter only through the accumulator register invariant. -/
structure LoopRegisters (p : Params) (thread : ThreadCoord (geometry p))
    (inputs : ReadParams) (sourceA sourceB : BitVec 64) (counterValue : Word)
    (accumulator : Fin 4 → ℝ) (state : MachineState) : Prop where
  aSource : state.registers 34=some (.bits 64 sourceA)
  bSource : state.registers 35=some (.bits 64 sourceB)
  aCopy : state.registers 13=some (.bits 32 (sharedACopy p thread))
  bCopy : state.registers 14=some (.bits 32 (sharedBCopy p thread))
  aRow : state.registers 15=some (.bits 32 (sharedARow p thread))
  bRow : state.registers 16=some (.bits 32 (sharedBRow p thread))
  parameters : ∀ slot : ParameterSlot,state.registers (slotDst slot)=some (inputs.value slot)
  counter : state.registers 20=some (.bits 32 counterValue)
  accumulators : ∀ i : Fin 4,state.registers (49+i.val)=some (.real .f32 (accumulator i))

theorem LoopRegisters.initial (p : Params) (thread : ThreadCoord (geometry p))
    (inputs : ReadParams) (s : MachineState)
    (regs : InitialLoopRegisters p thread inputs.n inputs.k inputs.a inputs.b s)
    (parameters : ∀ slot : ParameterSlot,s.registers (slotDst slot)=some (inputs.value slot)) :
    LoopRegisters p thread inputs
      (aCopySource p thread inputs.n inputs.k inputs.a)
      (bCopySource p thread inputs.n inputs.k inputs.b) 0 (fun _=>0) s :=
  ⟨regs.aSource,regs.bSource,regs.aCopy,regs.bCopy,regs.aRow,regs.bRow,parameters,
    regs.counter,regs.accumulators⟩

theorem slot_register_control (slot : ParameterSlot) : slotDst slot≤35 := by
  fin_cases slot <;> decide

theorem LoopRegisters.after_ldMatrix (p : Params) (thread : ThreadCoord (geometry p))
    (inputs : ReadParams) (sourceA sourceB : BitVec 64) (counter : Word)
    (accumulator : Fin 4 → ℝ) (s : MachineState)
    (regs : LoopRegisters p thread inputs sourceA sourceB counter accumulator s)
    (spec : LdMatrixInstruction) (d : MachineState.LdMatrixData spec)
    (destinations : ∀ i,43 ≤ spec.destination i ∧ spec.destination i≤48) :
    LoopRegisters p thread inputs sourceA sourceB counter accumulator (d.next s (geometry p) thread) := by
  have frame (register : Register) (range : register≤35 ∨ 49 ≤ register) :
      (d.next s (geometry p) thread).registers register=s.registers register := by
    exact MachineState.LdMatrixData.next_register_frame d s (geometry p) thread register (by
      intro i
      obtain ⟨lower,upper⟩:=destinations i
      rcases range with low | high <;> (dsimp only [Register] at *; omega))
  refine ⟨(frame 34 (Or.inl (by decide))).trans regs.aSource,
    (frame 35 (Or.inl (by decide))).trans regs.bSource,
    (frame 13 (Or.inl (by decide))).trans regs.aCopy,
    (frame 14 (Or.inl (by decide))).trans regs.bCopy,
    (frame 15 (Or.inl (by decide))).trans regs.aRow,
    (frame 16 (Or.inl (by decide))).trans regs.bRow,?_,
    (frame 20 (Or.inl (by decide))).trans regs.counter,?_⟩
  · intro slot
    exact (frame _ (Or.inl (slot_register_control slot))).trans (regs.parameters slot)
  · intro i
    exact (frame (49+i.val) (Or.inr (by change (49:Nat)≤49+i.val; omega))).trans (regs.accumulators i)

theorem load_a_destinations : ∀ i,43≤loadAInstruction.destination i ∧ loadAInstruction.destination i≤48 := by
  intro i
  change Fin 4 at i
  fin_cases i <;> decide
theorem load_b_destinations : ∀ i,43≤loadBInstruction.destination i ∧ loadBInstruction.destination i≤48 := by
  intro i
  change Fin 2 at i
  fin_cases i <;> decide

theorem mma_destination_index (i : Fin 4) : mmaInstruction.destination i=49+i.val := by
  fin_cases i <;> rfl

theorem LoopRegisters.after_mma (p : Params) (thread : ThreadCoord (geometry p))
    (inputs : ReadParams) (sourceA sourceB : BitVec 64) (counter : Word)
    (accumulator : Fin 4 → ℝ) (s : MachineState)
    (regs : LoopRegisters p thread inputs sourceA sourceB counter accumulator s)
    (d : MachineState.MmaData) :
    LoopRegisters p thread inputs sourceA sourceB counter d.result
      (d.next s (geometry p) thread mmaInstruction) := by
  have frame (register : Register) (range : register≤35) :
      (d.next s (geometry p) thread mmaInstruction).registers register=s.registers register := by
    exact MachineState.MmaData.next_register_frame d s (geometry p) thread mmaInstruction register (by
      intro i
      rw [mma_destination_index]
      dsimp only [Register] at *
      omega)
  refine ⟨(frame 34 (by decide)).trans regs.aSource,
    (frame 35 (by decide)).trans regs.bSource,
    (frame 13 (by decide)).trans regs.aCopy,
    (frame 14 (by decide)).trans regs.bCopy,
    (frame 15 (by decide)).trans regs.aRow,
    (frame 16 (by decide)).trans regs.bRow,?_,
    (frame 20 (by decide)).trans regs.counter,?_⟩
  · intro slot
    exact (frame _ (slot_register_control slot)).trans (regs.parameters slot)
  · intro i
    have hd : ((List.finRange 4).map mmaInstruction.destination).Nodup := by decide
    simpa only [mma_destination_index] using
      MachineState.MmaData.result_register d s (geometry p) thread mmaInstruction hd i

theorem tail_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (a b : BitVec 64) (counter : Word) (register : Register)
    (ha : register≠34) (hb : register≠35) (hc : register≠20) :
    (tailPrefix p thread s a b counter 4).registers register=s.registers register := by
  simp [tailPrefix,tailDst,tailValue,tailBarrier,MachineState.emitKinds,
    MachineState.write,MachineState.advance,PTX.put,ha,hb,hc]

theorem LoopRegisters.after_tail (p : Params) (thread : ThreadCoord (geometry p))
    (inputs : ReadParams) (sourceA sourceB : BitVec 64) (counter : Word)
    (accumulator : Fin 4 → ℝ) (s : MachineState)
    (regs : LoopRegisters p thread inputs sourceA sourceB counter accumulator s) :
    LoopRegisters p thread inputs (sourceA+32) (sourceB+32) (counter+16) accumulator
      (tailPrefix p thread s sourceA sourceB counter 4) := by
  obtain ⟨_,ha,hb,hc,hacc⟩:=tail_result_registers p thread s sourceA sourceB counter
  refine ⟨ha,hb,?_,?_,?_,?_,?_,hc,?_⟩
  · exact (tail_register_frame p thread s sourceA sourceB counter 13 (by decide) (by decide) (by decide)).trans regs.aCopy
  · exact (tail_register_frame p thread s sourceA sourceB counter 14 (by decide) (by decide) (by decide)).trans regs.bCopy
  · exact (tail_register_frame p thread s sourceA sourceB counter 15 (by decide) (by decide) (by decide)).trans regs.aRow
  · exact (tail_register_frame p thread s sourceA sourceB counter 16 (by decide) (by decide) (by decide)).trans regs.bRow
  · intro slot
    apply Eq.trans (tail_register_frame p thread s sourceA sourceB counter (slotDst slot) ?_ ?_ ?_) (regs.parameters slot)
    all_goals fin_cases slot <;> decide
  · intro i
    have frame:=hacc i
    rw [mma_destination_index] at frame
    exact frame.trans (regs.accumulators i)

#print axioms LoopRegisters.after_ldMatrix
#print axioms LoopRegisters.after_mma
#print axioms LoopRegisters.after_tail
end AmpereTiledMatmul
