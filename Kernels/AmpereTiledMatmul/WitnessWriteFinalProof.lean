import Kernels.AmpereTiledMatmul.WitnessWriteFrameProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem exit_writes (p : Params) (c : ActiveInput p) (state : MachineState)
    (old : WritesIn p c state) : WritesIn p c (exitResult p c.thread state) := by
  intro event operation access member memory written
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with earlier|fresh
  · exact old event operation access earlier memory written
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory

theorem stores_writes (p : Params) (c : ActiveInput p) (state : MachineState)
    (old : WritesIn p c state) (clock : state.instruction=92+15*(p.k.toNat/16)) :
    ∀ count,count≤4 → WritesIn p c (stores p c (finalAccumulator p c) state count) := by
  intro count
  induction count with
  | zero=>intro _;exact old
  | succ count ih=>
    intro bound
    have within : count<4:=by omega
    have previous:=ih (by omega)
    intro event operation access member memory written
    simp only [stores,within,↓reduceDIte] at member
    change event∈(stores p c (finalAccumulator p c) state count).events++[_] at member
    rcases List.mem_append.mp member with earlier|fresh
    · exact previous event operation access earlier memory written
    · simp only [List.mem_singleton] at fresh
      subst event;cases memory;cases written
      apply Or.inr
      refine ⟨⟨count,within⟩,?_,rfl⟩
      have currentClock:=stores_instruction p c (finalAccumulator p c) state count (by omega)
      rw [currentClock,clock]

theorem actual_final_writes (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) :
    WritesIn p c (runState p profile c.thread (chosenOracle p c defaultTail) (96+15*(p.k.toNat/16))) := by
  obtain ⟨state,runBoundary,boundary⟩:=actual_full_k_history p profile c defaultTail
  let count:=p.k.toNat/16
  have boundaryProjection:=actual_k_writes p profile c _ le_rfl
  rw [runBoundary] at boundaryProjection
  let last:=partialProduct p c.initial c.a c.b c.pre c.thread c.active count
  let guarded:=loopGuarded state (counterAt 0 count) p.k
  have inactive:=loop_inactive_at_tile_count p.k c.pre.innerDivisible
  have guardFrame:=loop_guard_control state (counterAt 0 count) p.k
  have guardRun:=loop_guard_at_visit p profile c.thread (chosenOracle p c defaultTail)
    (75+15*count) (inputs p) _ _ (counterAt 0 count) last state
    boundary.registers runBoundary boundary.pc boundary.status
  have guardRunHere : runState p profile c.thread (chosenOracle p c defaultTail) (77+15*count)=guarded:=by
    have time : 75+15*count+2=77+15*count:=by omega
    simpa only [time,inputs,launchReadParams] using guardRun
  have guardPC : guarded.pc=90:=by
    change (loopGuarded state (counterAt 0 count) p.k).pc=90
    unfold loopGuarded
    rw [inactive]
    rfl
  have guardStatus : guarded.status=.running:=guardFrame.1.trans boundary.status
  have guardKeep (register : Register) (nonzero : register≠0) :
      guarded.registers register=state.registers register:=
    loop_guard_register_frame state (counterAt 0 count) p.k register nonzero
  have guardOutput : OutputAddressRegisters p c.thread p.n p.c guarded:=
    ⟨(guardKeep 7 (by decide)).trans boundary.output.lane,
     (guardKeep 31 (by decide)).trans boundary.output.row,
     (guardKeep 32 (by decide)).trans boundary.output.column,
     (guardKeep 2 (by decide)).trans boundary.output.columns,
     (guardKeep 27 (by decide)).trans boundary.output.destination⟩
  have guardProjection : WritesIn p c guarded:=by
    exact writes_in_of_events_eq p c state guarded boundaryProjection guardFrame.2.2.2.1
  have guardRegisters:=LoopRegisters.after_guard p c.thread (inputs p) _ _ (counterAt 0 count)
    last state boundary.registers
  let beforeStores:=outputAddressPrefix p c.thread p.n p.c guarded 14
  have addressesRun:=actual_output_addresses p profile c.thread (chosenOracle p c defaultTail)
    (77+15*count) p.n p.c guarded guardOutput guardRunHere guardPC guardStatus 14 (by decide)
  have addressesRunHere : runState p profile c.thread (chosenOracle p c defaultTail) (91+15*count)=beforeStores:=by
    have time : 77+15*count+14=91+15*count:=by omega
    simpa only [time] using addressesRun
  have addressesFrame:=output_address_frame p c.thread p.n p.c guarded 14 (by decide)
  have addressesPC : beforeStores.pc=104:=by
    have first:=addressesFrame.1
    change beforeStores.pc=guarded.pc+14 at first
    omega
  have addressProjection : WritesIn p c beforeStores:=by
    exact writes_in_of_events_eq p c guarded beforeStores guardProjection addressesFrame.2.2.2.2
  have addressesStatus : beforeStores.status=.running:=addressesFrame.2.1.trans guardStatus
  have pointers:=output_address_results p c.thread p.n p.c guarded
  have accumulators (i : Fin 4) : beforeStores.registers (49+i.val)=some (.real .f32 (last i)):=
    (output_address_keeps_accumulators p c.thread p.n p.c guarded i).trans (guardRegisters.accumulators i)

  have addressesClock : beforeStores.instruction=92+15*count:=by
    have clock:=addressesFrame.2.2.2.1
    change beforeStores.instruction=guarded.instruction+14 at clock
    rw [clock,guardFrame.2.2.1,boundary.clock]
    omega
  obtain ⟨retRun,_⟩:=actual_stores_ret p profile c (chosenOracle p c defaultTail)
    (91+15*count) beforeStores last addressesRunHere addressesPC addressesStatus pointers.1 pointers.2 accumulators
  have time : 91+15*count+5=96+15*count:=by omega
  rw [time] at retRun
  change WritesIn p c (runState p profile c.thread (chosenOracle p c defaultTail) (96+15*count))
  rw [retRun]
  exact exit_writes p c (stores p c last beforeStores 4)
    (stores_writes p c beforeStores addressProjection addressesClock 4 (by decide))

#print axioms actual_final_writes
end AmpereTiledMatmul.Witness
