import Kernels.AmpereTiledMatmul.WitnessGroupProductProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Reverse classification of every actual MMA appearing in one source
iteration of the constructed execution. No Consistent/matching premise. -/
theorem actual_slice_new_mma (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) (slice : Nat) (before : slice<p.k.toNat/16) :
    ∀ event point record,
      event∈(runState p profile c.thread (chosenOracle p c tail) (75+15*(slice+1))).events →
      event.origin=.program point → event.kind=.mma16816 record →
      event∈(runState p profile c.thread (chosenOracle p c tail) (75+15*slice)).events ∨
        point=⟨(geometry p).threadId c.thread,85+15*slice,0,0⟩ := by
  let thread:=c.thread
  let O:=chosenOracle p c tail
  let steps:=96+15*(p.k.toNat/16)
  let accumulator:=partialProduct p c.initial c.a c.b c.pre c.thread c.active slice
  obtain ⟨s,runBoundary,boundary⟩:=actual_k_history p profile c tail slice (Nat.le_of_lt before)
  have hstart : runState p profile thread O (75+15*slice)=s:=runBoundary
  have hpc : s.pc=75:=boundary.pc
  have hs : s.status=.running:=boundary.status
  have regs : LoopRegisters p thread (AmpereTiledMatmul.Witness.inputs p)
      (pointerAt (aCopySource p thread p.n p.k p.a) slice)
      (pointerAt (bCopySource p thread p.n p.k p.b) slice)
      (counterAt 0 slice) accumulator s:=boundary.registers
  let index:=75+15*slice
  let inputs:=AmpereTiledMatmul.Witness.inputs p
  let a:=pointerAt (aCopySource p thread p.n p.k p.a) slice
  let b:=pointerAt (bCopySource p thread p.n p.k p.b) slice
  let counter:=counterAt 0 slice
  have active : loopInactive counter inputs.k=false:=loop_active_before_tiles p.k slice before
  have hexit : (runState p profile thread O steps).status=.exited:=actual_active_exit p profile c tail
  let guarded:=loopGuarded s counter inputs.k
  have runGuard:=loop_guard_at_visit p profile thread O index inputs a b counter accumulator s
    regs hstart hpc hs
  have guardFrame:=loop_guard_control s counter inputs.k
  have guardPC : guarded.pc=77 := by
    rw [guardFrame.2.2.2.2 active,hpc]
  have guardStatus : guarded.status=.running:=guardFrame.1.trans hs
  have guardRegs : LoopRegisters p thread inputs a b counter accumulator guarded:=
    LoopRegisters.after_guard p thread inputs a b counter accumulator s regs
  obtain ⟨copyA,copyB,readA,readB,writeA,writeB,queryA,queryB,runCopyA,runCopyB,dataA,dataB,
    copyEvents,copyQuery,copyRegs,copyStatus,copyPC,copyInstruction⟩:=
    two_actual_loop_copies p profile thread O steps (index+2) hexit
      inputs a b counter accumulator guarded runGuard guardPC guardStatus guardRegs
  change runState p profile thread O (index+4)=copyB at runCopyB
  have copyEndPC : copyB.pc=79:=by rw [copyPC,guardPC]
  have copyEndStatus : copyB.status=.running:=copyStatus.trans guardStatus
  have copyEndRegs : LoopRegisters p thread inputs a b counter accumulator copyB:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator guarded copyB guardRegs copyRegs
  let published:=copyPublished p thread copyB
  have runPublished:=loop_publication_at_visit p profile thread O (index+4) copyB
    runCopyB copyEndPC copyEndStatus
  change runState p profile thread O (index+7)=published at runPublished
  have publishFrame:=publication_control_frame p thread copyB
  have publishPC : published.pc=82:=by rw [publishFrame.1,copyEndPC]
  have publishStatus : published.status=.running:=publishFrame.2.2.1.trans copyEndStatus
  have publishRegs : LoopRegisters p thread inputs a b counter accumulator published:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator copyB published copyEndRegs
      publishFrame.2.2.2.2
  obtain ⟨loadA,loadB,dA,dB,runLoadA,runLoadB,validA,validB,_,_,loadBPC,loadBClock,loadBStatus,_⟩:=
    two_actual_matrix_loads p profile thread O steps (index+7)
      hexit published runPublished publishPC publishStatus
  change runState p profile thread O (index+9)=loadB at runLoadB
  have loadBPC84 : loadB.pc=84:=by rw [loadBPC,publishPC]
  have loadBRunning : loadB.status=.running:=loadBStatus.trans publishStatus
  obtain ⟨product,d,runProduct,validMma,productPC,_,productStatus,_,_⟩:=
    actual_mma_at_visit p profile thread O steps (index+9)
      hexit loadB runLoadB loadBPC84 loadBRunning
  change runState p profile thread O (index+10)=product at runProduct
  have regsA : LoopRegisters p thread inputs a b counter accumulator loadA := by
    rw [validA.nextState]
    exact LoopRegisters.after_ldMatrix p thread inputs a b counter accumulator published publishRegs
      loadAInstruction dA load_a_destinations
  have regsB : LoopRegisters p thread inputs a b counter accumulator loadB := by
    rw [validB.nextState]
    exact LoopRegisters.after_ldMatrix p thread inputs a b counter accumulator loadA regsA
      loadBInstruction dB load_b_destinations
  have regsProduct : LoopRegisters p thread inputs a b counter d.result product := by
    rw [validMma.2.2.2.2.2.2]
    exact LoopRegisters.after_mma p thread inputs a b counter accumulator loadB regsB d
  have productPC85 : product.pc=85:=by rw [productPC,loadBPC84]
  have productRunning : product.status=.running:=productStatus.trans loadBRunning
  have runTail:=actual_loop_tail p profile thread O (index+10) product a b counter
    runProduct productPC85 productRunning regsProduct.aSource regsProduct.bSource regsProduct.counter
  change runState p profile thread O (index+15)=tailPrefix p thread product a b counter 4 at runTail



  have startClock : s.instruction=index+1:=by
    have known:=boundary.clock
    dsimp only [index]
    omega
  have mmaClock : loadB.instruction=85+15*slice:=by
    rw [loadBClock,publishFrame.2.1,copyInstruction,guardFrame.2.2.1,startClock]
    dsimp only [index]
    omega
  intro event point record member origin kind
  have time : 75+15*(slice+1)=index+15:=by dsimp only [index];omega
  rw [time,runTail] at member
  change event∈product.events++[_,_] at member
  rcases List.mem_append.mp member with member | fresh
  · rw [validMma.2.2.2.2.2.2,d.emitted_event] at member
    rcases List.mem_append.mp member with member | fresh
    · rw [validB.nextState,dB.emitted_events] at member
      rcases List.mem_append.mp member with earlier | readsB
      · rcases List.mem_append.mp earlier with member | controlB
        · rw [validA.nextState,dA.emitted_events] at member
          rcases List.mem_append.mp member with earlier | readsA
          · rcases List.mem_append.mp earlier with member | controlA
            · change event∈(copyPublished p thread copyB).events at member
              rw [publication_actual_events] at member
              rcases List.mem_append.mp member with member | publication
              · rw [copyEvents] at member
                rcases List.mem_append.mp member with earlier | copyBEvent
                · rcases List.mem_append.mp earlier with member | copyAEvent
                  · apply Or.inl
                    rw [guardFrame.2.2.2.1] at member
                    rw [hstart]
                    exact member
                  · exact False.elim (copy_events_no_mma p thread guarded.instruction readA writeA event record copyAEvent kind)
                · exact False.elim (copy_events_no_mma p thread (guarded.instruction+1) readB writeB event record copyBEvent kind)
              · simp only [List.mem_cons,List.not_mem_nil,or_false] at publication
                rcases publication with rfl | rfl | rfl | rfl <;> cases kind
            · simp only [List.mem_singleton] at controlA
              subst event;cases kind
          · obtain ⟨i,_,rfl⟩:=List.mem_map.mp readsA
            cases kind
        · simp only [List.mem_singleton] at controlB
          subst event;cases kind
      · obtain ⟨i,_,rfl⟩:=List.mem_map.mp readsB
        cases kind
    · simp only [List.mem_singleton] at fresh
      subst event
      have pointEq : point=⟨(geometry p).threadId thread,loadB.instruction,0,0⟩:=EventOrigin.program.inj origin.symm
      exact Or.inr (by simpa only [mmaClock] using pointEq)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with rfl | rfl <;> cases kind

#print axioms actual_slice_new_mma
end AmpereTiledMatmul.Witness
