import Kernels.AmpereTiledMatmul.WitnessLoadBProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

noncomputable def loadedMatrices (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (s : MachineState) : MachineState:=
  (bData p c slice).next ((aData p c slice).next s (geometry p) c.thread) (geometry p) c.thread

theorem loaded_a_registers (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (s : MachineState) (matrix : Fin 4) :
    (loadedMatrices p c slice s).registers (loadAInstruction.destination matrix)=
      some (.packedReal .f16 2 (aValues p c slice matrix)) := by
  have keep:=load_b_keeps_a_registers p c.thread (bData p c slice)
    ((aData p c slice).next s (geometry p) c.thread) matrix
  have value:=MachineState.LdMatrixData.result_register (aData p c slice) s (geometry p) c.thread
    (by decide) matrix
  exact keep.trans value

theorem loaded_b_registers (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (s : MachineState) (matrix : Fin 2) :
    (loadedMatrices p c slice s).registers (loadBInstruction.destination matrix)=
      some (.packedReal .f16 2 (bValues p c slice matrix)) :=
  MachineState.LdMatrixData.result_register (bData p c slice)
    ((aData p c slice).next s (geometry p) c.thread) (geometry p) c.thread (by decide) matrix

/-- The two original matrix-load instructions are constructed positively.
This does not use the reverse classification lemma requiring Complete. -/
theorem actual_matrix_prefix (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) (slice : Fin (p.k.toNat/16))
    (index : Nat) (s : MachineState) (counter : Word) (accumulator : Fin 4 → ℝ)
    (runStart : runState p profile c.thread (chosenOracle p c tail) index=s)
    (pc : s.pc=82) (status : s.status=.running) (query : s.query=2+26*slice.val)
    (regs : LoopRegisters p c.thread (inputs p)
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val) counter accumulator s) :
    runState p profile c.thread (chosenOracle p c tail) (index+2)=loadedMatrices p c slice s ∧
    (loadedMatrices p c slice s).pc=84 ∧
    (loadedMatrices p c slice s).status=.running ∧
    (loadedMatrices p c slice s).query=22+26*slice.val ∧
    (loadedMatrices p c slice s).instruction=s.instruction+2 ∧
    LoopRegisters p c.thread (inputs p)
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
      counter accumulator (loadedMatrices p c slice s) := by
  let afterA:=(aData p c slice).next s (geometry p) c.thread
  have frameA:=load_a_control p c.thread (aData p c slice) s
  have afterAPC : afterA.pc=83:=by
    have first:=frameA.1
    change afterA.pc=s.pc+1 at first
    omega
  have afterAStatus : afterA.status=.running:=frameA.2.2.1.trans status
  have afterAQuery : afterA.query=15+26*slice.val:=by
    have last:=frameA.2.2.2
    change afterA.query=s.query+13 at last
    omega
  have afterARegs:=LoopRegisters.after_ldMatrix p c.thread (inputs p) _ _ counter accumulator s regs
    loadAInstruction (aData p c slice) load_a_destinations
  have runA : runState p profile c.thread (chosenOracle p c tail) (index+1)=afterA:=
    MachineState.run_step_of_eval program (geometry p) c.thread profile (memory p)
      (chosenOracle p c tail) index s afterA (.ldMatrix loadAInstruction) runStart status
      (by rw [pc];exact load_a_source_fetch) (eval_a_matrix p c tail slice s query regs.aRow)
  have runB : runState p profile c.thread (chosenOracle p c tail) (index+2)=loadedMatrices p c slice s:=by
    simpa only [Nat.add_assoc] using MachineState.run_step_of_eval program (geometry p) c.thread
      profile (memory p) (chosenOracle p c tail) (index+1) afterA (loadedMatrices p c slice s)
      (.ldMatrix loadBInstruction) runA afterAStatus
      (by rw [afterAPC];exact load_b_source_fetch)
      (eval_b_matrix p c tail slice afterA afterAQuery afterARegs.bRow)
  have frameB:=load_b_control p c.thread (bData p c slice) afterA
  refine ⟨runB,?_,frameB.2.2.1.trans afterAStatus,?_,?_,?_⟩
  · have first:=frameB.1
    change (loadedMatrices p c slice s).pc=afterA.pc+1 at first
    omega
  · have result:=frameB.2.2.2
    change (loadedMatrices p c slice s).query=afterA.query+7 at result
    omega
  · have result:=frameB.2.1
    have first:=frameA.2.1
    change (loadedMatrices p c slice s).instruction=afterA.instruction+1 at result
    change afterA.instruction=s.instruction+1 at first
    omega
  · exact LoopRegisters.after_ldMatrix p c.thread (inputs p) _ _ counter accumulator afterA afterARegs
      loadBInstruction (bData p c slice) load_b_destinations

theorem loaded_low_register_frame (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (s : MachineState) (register : Register) (low : register≤32) :
    (loadedMatrices p c slice s).registers register=s.registers register := by
  have first:=MachineState.LdMatrixData.next_register_frame (aData p c slice) s
    (geometry p) c.thread register (by
      intro i
      have bounds:=load_a_destinations i
      dsimp only [Register] at *
      omega)
  have second:=MachineState.LdMatrixData.next_register_frame (bData p c slice)
    ((aData p c slice).next s (geometry p) c.thread) (geometry p) c.thread register (by
      intro i
      have bounds:=load_b_destinations i
      dsimp only [Register] at *
      omega)
  exact second.trans first

#print axioms loaded_a_registers
#print axioms loaded_b_registers
#print axioms actual_matrix_prefix
end AmpereTiledMatmul.Witness
