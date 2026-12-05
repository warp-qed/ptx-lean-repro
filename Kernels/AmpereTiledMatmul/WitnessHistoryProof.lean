import Kernels.AmpereTiledMatmul.WitnessIterationProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A proof invariant for this particular positively constructed witness,
not a new condition imposed on the model or on the original Pre. -/
structure LoopBoundary (p : Params) (c : ActiveInput p) (count : Nat) (state : MachineState) : Prop where
  pc : state.pc=75
  status : state.status=.running
  query : state.query=26*count
  clock : state.instruction=76+15*count
  registers : LoopRegisters p c.thread (inputs p)
    (pointerAt (aCopySource p c.thread p.n p.k p.a) count)
    (pointerAt (bCopySource p c.thread p.n p.k p.b) count)
    (counterAt 0 count)
    (partialProduct p c.initial c.a c.b c.pre c.thread c.active count) state
  output : OutputAddressRegisters p c.thread p.n p.c state

theorem actual_entry_boundary (p : Params) (c : ActiveInput p) :
    LoopBoundary p c 0 (entry p c.thread) := by
  have frame:=entry_control p c.thread c.active
  have zero : partialProduct p c.initial c.a c.b c.pre c.thread c.active 0=(fun _=>0):=by
    funext i
    exact partial_product_zero p c.initial c.a c.b c.pre c.thread c.active i
  refine ⟨frame.1,frame.2.1,frame.2.2.1,frame.2.2.2,?_,?_⟩
  · simpa only [zero,pointerAt,counterAt] using entry_registers p c.thread c.active
  · exact shared_initial_output_registers p c.thread p.m p.n p.k p.a p.b p.c
      (start p c.thread) c.active (start_registers p c.thread 4) (start_registers p c.thread 2)

/-- Every finite original K prefix is constructed independently of Complete
or Consistent. The original divisibility/bounds are carried by ActiveInput.Pre. -/
theorem actual_k_history (p : Params) (profile : MachineProfile) (c : ActiveInput p) (tail : Oracle) :
    ∀ count,count≤p.k.toNat/16 →
      ∃ state : MachineState,
        runState p profile c.thread (chosenOracle p c tail) (75+15*count)=state ∧
        LoopBoundary p c count state := by
  intro count
  induction count with
  | zero=>
    intro _
    have runEntry : runState p profile c.thread (chosenOracle p c tail) 75=entry p c.thread:=by
      unfold chosenOracle
      exact actual_entry p profile c.thread _ c.active
    exact ⟨entry p c.thread,runEntry,actual_entry_boundary p c⟩
  | succ count ih=>
    intro bound
    obtain ⟨state,runStateHere,boundary⟩:=ih (by omega)
    let slice : Fin (p.k.toNat/16):=⟨count,by omega⟩
    obtain ⟨next,runNext,pc,status,query,clock,registers,frame⟩:=
      actual_iteration p profile c tail slice (75+15*count) state
        (partialProduct p c.initial c.a c.b c.pre c.thread c.active count)
        runStateHere boundary.pc boundary.status boundary.query boundary.registers
    have output : OutputAddressRegisters p c.thread p.n p.c next:=
      ⟨(frame 7 (by decide) (by decide) (by decide)).trans boundary.output.lane,
       (frame 31 (by decide) (by decide) (by decide)).trans boundary.output.row,
       (frame 32 (by decide) (by decide) (by decide)).trans boundary.output.column,
       (frame 2 (by decide) (by decide) (by decide)).trans boundary.output.columns,
       (frame 27 (by decide) (by decide) (by decide)).trans boundary.output.destination⟩
    refine ⟨next,?_,⟨pc,status,query,?_,registers,output⟩⟩
    · have time : 75+15*count+15=75+15*(count+1):=by omega
      simpa only [time] using runNext
    · have previous:=boundary.clock
      change next.instruction=state.instruction+15 at clock
      omega

theorem actual_full_k_history (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    ∃ state : MachineState,
      runState p profile c.thread (chosenOracle p c tail) (75+15*(p.k.toNat/16))=state ∧
      LoopBoundary p c (p.k.toNat/16) state :=
  actual_k_history p profile c tail _ le_rfl

#print axioms actual_entry_boundary
#print axioms actual_k_history
#print axioms actual_full_k_history
end AmpereTiledMatmul.Witness
