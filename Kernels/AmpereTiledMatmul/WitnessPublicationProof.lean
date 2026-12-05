import Kernels.AmpereTiledMatmul.WitnessCopyEvalProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Positive actual seven-instruction prefix of any active K iteration:
guard, A/B copies, commit, full wait and CTA publication. No Complete,
Consistent or protocol certificate is assumed in constructing this prefix. -/
theorem actual_slice_publication (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) (slice : Fin (p.k.toNat/16))
    (index : Nat) (s : MachineState) (accumulator : Fin 4 → ℝ)
    (runStart : runState p profile c.thread (chosenOracle p c tail) index=s)
    (pc : s.pc=75) (status : s.status=.running)
    (query : s.query=26*slice.val)
    (regs : LoopRegisters p c.thread (inputs p)
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
      (counterAt 0 slice.val) accumulator s) :
    ∃ published : MachineState,
      runState p profile c.thread (chosenOracle p c tail) (index+7)=published ∧
      published.pc=82 ∧ published.status=.running ∧ published.query=2+26*slice.val ∧
      published.instruction=s.instruction+7 ∧
      LoopRegisters p c.thread (inputs p)
        (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
        (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
        (counterAt 0 slice.val) accumulator published ∧
      (∀ register : Register,register≠0 → published.registers register=s.registers register) := by
  let guarded:=loopGuarded s (counterAt 0 slice.val) p.k
  have runGuard:=loop_guard_at_visit p profile c.thread (chosenOracle p c tail)
    index (inputs p) _ _ (counterAt 0 slice.val) accumulator s regs runStart pc status
  have guardFrame:=loop_guard_control s (counterAt 0 slice.val) p.k
  have activeCounter:=loop_active_before_tiles p.k slice.val slice.isLt
  have guardedPC : guarded.pc=77:=by
    have nextPC:=guardFrame.2.2.2.2 activeCounter
    change guarded.pc=s.pc+2 at nextPC
    omega
  have guardedStatus : guarded.status=.running:=guardFrame.1.trans status
  have guardedQuery : guarded.query=26*slice.val:=guardFrame.2.1.trans query
  have guardedRegs:=LoopRegisters.after_guard p c.thread (inputs p) _ _ _ accumulator s regs
  obtain ⟨readA,writeA,_,_,evalA⟩:=
    eval_a_copy p c tail slice guarded (counterAt 0 slice.val) accumulator guardedRegs guardedQuery
  let afterA : MachineState:=
    ({guarded with query:=guarded.query+1,events:=guarded.events++
      cpAsyncEvents ((geometry p).threadId c.thread) guarded.instruction (some readA) writeA}).advance
  have afterAPC : afterA.pc=78:=by change guarded.pc+1=78;omega
  have afterAStatus : afterA.status=.running:=guardedStatus
  have afterAQuery : afterA.query=1+26*slice.val:=by change guarded.query+1=1+26*slice.val;omega
  have afterARegs : LoopRegisters p c.thread (inputs p) _ _
      (counterAt 0 slice.val) accumulator afterA:=
    LoopRegisters.of_registers_eq p c.thread (inputs p) _ _ _ accumulator guarded afterA guardedRegs rfl
  have runA : runState p profile c.thread (chosenOracle p c tail) (index+3)=afterA:=by
    simpa only [Nat.add_assoc] using MachineState.run_step_of_eval program (geometry p) c.thread
      profile (memory p) (chosenOracle p c tail) (index+2) guarded afterA (.cpAsync copyAInstruction)
      runGuard guardedStatus (by rw [guardedPC];exact copy_a_source_fetch) evalA
  obtain ⟨readB,writeB,_,_,evalB⟩:=
    eval_b_copy p c tail slice afterA (counterAt 0 slice.val) accumulator afterARegs afterAQuery
  let afterB : MachineState:=
    ({afterA with query:=afterA.query+1,events:=afterA.events++
      cpAsyncEvents ((geometry p).threadId c.thread) afterA.instruction (some readB) writeB}).advance
  have afterBPC : afterB.pc=79:=by change afterA.pc+1=79;omega
  have afterBStatus : afterB.status=.running:=afterAStatus
  have afterBQuery : afterB.query=2+26*slice.val:=by change afterA.query+1=2+26*slice.val;omega
  have afterBRegs : LoopRegisters p c.thread (inputs p) _ _
      (counterAt 0 slice.val) accumulator afterB:=
    LoopRegisters.of_registers_eq p c.thread (inputs p) _ _ _ accumulator afterA afterB afterARegs rfl
  have runB : runState p profile c.thread (chosenOracle p c tail) (index+4)=afterB:=by
    simpa only [Nat.add_assoc] using MachineState.run_step_of_eval program (geometry p) c.thread
      profile (memory p) (chosenOracle p c tail) (index+3) afterA afterB (.cpAsync copyBInstruction)
      runA afterAStatus (by rw [afterAPC];exact copy_b_source_fetch) evalB
  let published:=copyPublished p c.thread afterB
  have publication:=loop_publication_at_visit p profile c.thread (chosenOracle p c tail)
    (index+4) afterB runB afterBPC afterBStatus
  have frame:=publication_control_frame p c.thread afterB
  refine ⟨published,?_,?_,frame.2.2.1.trans afterBStatus,frame.2.2.2.1.trans afterBQuery,?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using publication
  · change (copyPublished p c.thread afterB).pc=82
    rw [frame.1,afterBPC]
  · change (copyPublished p c.thread afterB).instruction=s.instruction+7
    rw [frame.2.1]
    change guarded.instruction+1+1+3=s.instruction+7
    change (loopGuarded s (counterAt 0 slice.val) p.k).instruction+1+1+3=s.instruction+7
    rw [guardFrame.2.2.1]
  · exact LoopRegisters.of_registers_eq p c.thread (inputs p) _ _ _ accumulator afterB published
      afterBRegs frame.2.2.2.2
  · intro register nonzero
    change (copyPublished p c.thread afterB).registers register=s.registers register
    rw [frame.2.2.2.2]
    change guarded.registers register=s.registers register
    exact loop_guard_register_frame s (counterAt 0 slice.val) p.k register nonzero

#print axioms actual_slice_publication
end AmpereTiledMatmul.Witness
