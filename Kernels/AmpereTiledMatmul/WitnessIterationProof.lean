import Kernels.AmpereTiledMatmul.WitnessMmaEvalProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Positive construction of the complete original fifteen-instruction K
iteration. Its collective/memory consistency is not assumed or concluded here. -/
theorem actual_iteration (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) (slice : Fin (p.k.toNat/16))
    (index : Nat) (s : MachineState) (accumulator : Fin 4 → ℝ)
    (runStart : runState p profile c.thread (chosenOracle p c tail) index=s)
    (pc : s.pc=75) (status : s.status=.running)
    (query : s.query=26*slice.val)
    (regs : LoopRegisters p c.thread (inputs p)
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
      (counterAt 0 slice.val) accumulator s) :
    ∃ next : MachineState,
      runState p profile c.thread (chosenOracle p c tail) (index+15)=next ∧
      next.pc=75 ∧ next.status=.running ∧ next.query=26*(slice.val+1) ∧
      next.instruction=s.instruction+15 ∧
      LoopRegisters p c.thread (inputs p)
        (pointerAt (aCopySource p c.thread p.n p.k p.a) (slice.val+1))
        (pointerAt (bCopySource p c.thread p.n p.k p.b) (slice.val+1))
        (counterAt 0 (slice.val+1))
        (partialProduct p c.initial c.a c.b c.pre c.thread c.active (slice.val+1)) next ∧
      (∀ register : Register,register≤32 → register≠0 → register≠20 →
        next.registers register=s.registers register) := by
  obtain ⟨published,runPublished,publishedPC,publishedStatus,publishedQuery,publishedClock,publishedRegs,publishedFrame⟩:=
    actual_slice_publication p profile c tail slice index s accumulator runStart pc status query regs
  obtain ⟨runLoaded,loadedPC,loadedStatus,loadedQuery,loadedClock,loadedRegs⟩:=
    actual_matrix_prefix p profile c tail slice (index+7) published (counterAt 0 slice.val)
      accumulator runPublished publishedPC publishedStatus publishedQuery publishedRegs
  have runLoadedHere : runState p profile c.thread (chosenOracle p c tail) (index+9)=
      loadedMatrices p c slice published:=by simpa only [Nat.add_assoc] using runLoaded
  let input:=loadedMatrices p c slice published
  let data:=sliceMmaData p c slice accumulator
  let output:=data.next input (geometry p) c.thread mmaInstruction
  have evalMma:=eval_slice_mma p c tail slice published accumulator loadedQuery loadedRegs.accumulators
  have runMma : runState p profile c.thread (chosenOracle p c tail) (index+10)=output:=by
    simpa only [Nat.add_assoc] using MachineState.run_step_of_eval program (geometry p) c.thread
      profile (memory p) (chosenOracle p c tail) (index+9) input output (.mma16816 mmaInstruction)
      runLoadedHere loadedStatus (by rw [loadedPC];exact mma_source_fetch) evalMma
  have outputPC : output.pc=85:=by
    change input.pc+1=85
    change input.pc=84 at loadedPC
    omega
  have outputStatus : output.status=.running:=loadedStatus
  have outputQuery : output.query=26+26*slice.val:=by
    change input.query+4=26+26*slice.val
    change input.query=22+26*slice.val at loadedQuery
    omega
  have outputClock : output.instruction=s.instruction+10:=by
    change input.instruction+1=s.instruction+10
    change input.instruction=published.instruction+2 at loadedClock
    omega
  have outputRegs:=LoopRegisters.after_mma p c.thread (inputs p) _ _ (counterAt 0 slice.val)
    accumulator input loadedRegs data
  let next:=tailPrefix p c.thread output
    (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
    (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
    (counterAt 0 slice.val) 4
  have runTail:=actual_loop_tail p profile c.thread (chosenOracle p c tail) (index+10) output
    _ _ (counterAt 0 slice.val) runMma outputPC outputStatus
    outputRegs.aSource outputRegs.bSource outputRegs.counter
  have frame:=tail_prefix_control p c.thread output
    (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
    (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
    (counterAt 0 slice.val) 4 (by decide)
  refine ⟨next,?_,?_,frame.1.trans outputStatus,?_,?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using runTail
  · exact (tail_result_registers p c.thread output _ _ (counterAt 0 slice.val)).1
  · have result:=frame.2.2.1
    change next.query=output.query at result
    omega
  · have result:=frame.2.1
    change next.instruction=output.instruction+1+4 at result
    omega
  · exact LoopRegisters.after_tail p c.thread (inputs p) _ _ (counterAt 0 slice.val)
      data.result output outputRegs
  · intro register low nonpredicate noncounter
    dsimp only [Register] at *
    have loadFrame:=loaded_low_register_frame p c slice published register low
    have mmaFrame:=MachineState.MmaData.next_register_frame data input (geometry p) c.thread
      mmaInstruction register (by
        intro i
        rw [mma_destination_index]
        dsimp only [Register] at *
        omega)
    have not34 : register≠34:=Nat.ne_of_lt (Nat.lt_of_le_of_lt low (by decide : (32:Nat)<34))
    have not35 : register≠35:=Nat.ne_of_lt (Nat.lt_of_le_of_lt low (by decide : (32:Nat)<35))
    have tailFrame:=AmpereTiledMatmul.tail_register_frame p c.thread output
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
      (counterAt 0 slice.val) register not34 not35 noncounter
    exact tailFrame.trans (mmaFrame.trans (loadFrame.trans (publishedFrame register nonpredicate)))

#print axioms actual_iteration
end AmpereTiledMatmul.Witness
