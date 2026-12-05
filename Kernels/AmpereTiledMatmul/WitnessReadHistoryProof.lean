import Kernels.AmpereTiledMatmul.WitnessReadFrameProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem actual_slice_positive_reads (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) (slice : Nat) (before : slice<p.k.toNat/16)
    (old : ReadEvents (PositiveReadAt p c) (runState p profile c.thread (chosenOracle p c tail) (75+15*slice)).events) :
    ReadEvents (PositiveReadAt p c) (runState p profile c.thread (chosenOracle p c tail) (75+15*(slice+1))).events := by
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





  have guardQuery : guarded.query=26*slice:=by
    rw [guardFrame.2.1,boundary.query]
  let sliceIndex : Fin (p.k.toNat/16):=⟨slice,before⟩
  obtain ⟨canonicalReadA,canonicalWriteA,_,_,evalA⟩:=
    eval_a_copy p c tail sliceIndex guarded counter accumulator guardRegs guardQuery
  have canonicalRunA:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O
    (index+2) guarded _ (.cpAsync copyAInstruction) runGuard guardStatus
    (by rw [guardPC];exact copy_a_source_fetch) evalA
  have firstEq:=runCopyA.symm.trans canonicalRunA
  have firstQuery : copyA.query=1+26*slice:=by
    rw [firstEq]
    change guarded.query+1=1+26*slice
    rw [guardQuery]
    omega
  obtain ⟨accessA,readAEq,inputA,_⟩:=a_actual_copy_payload p c tail sliceIndex guarded
    readA writeA queryA guardQuery dataA
  obtain ⟨accessB,readBEq,inputB,_⟩:=b_actual_copy_payload p c tail sliceIndex copyA
    readB writeB queryB firstQuery dataB
  rw [readAEq,readBEq] at copyEvents
  have pubQuery : published.query=2+26*slice:=by
    rw [publishFrame.2.2.2.1,copyQuery,guardFrame.2.1,boundary.query]
    omega
  have dataAEq:=a_actual_data_unique p c tail sliceIndex published loadA dA pubQuery publishRegs.aRow validA
  have aQuery : loadA.query=15+26*slice:=by
    rw [validA.nextState]
    change published.query+13=15+26*slice
    rw [pubQuery]
    omega
  have dataBEq:=b_actual_data_unique p c tail sliceIndex loadA loadB dB aQuery regsA.bRow validB
  have guardClock : guarded.instruction=78+15*slice:=by
    rw [guardFrame.2.2.1,boundary.clock];omega
  have commitClock : copyB.instruction=80+15*slice:=by rw [copyInstruction,guardClock];omega
  have pubClock : published.instruction=83+15*slice:=by rw [publishFrame.2.1,commitClock];omega
  have aClock : loadA.instruction=84+15*slice:=by
    rw [validA.nextState]
    change published.instruction+1=84+15*slice
    rw [pubClock];omega

  have previous : ReadEvents (PositiveReadAt p c) s.events:=by
    rw [← hstart];exact old
  have guardedForm : ReadEvents (PositiveReadAt p c) guarded.events:=by
    rw [guardFrame.2.2.2.1];exact previous
  have copyForm : ReadEvents (PositiveReadAt p c) copyB.events:=by
    rw [copyEvents]
    exact (read_events_append (PositiveReadAt p c) _ _).mpr
      ⟨(read_events_append (PositiveReadAt p c) _ _).mpr
        ⟨guardedForm,copy_positive_reads p c ((geometry p).threadId thread) guarded.instruction accessA writeA inputA⟩,
       copy_positive_reads p c ((geometry p).threadId thread) (guarded.instruction+1) accessB writeB inputB⟩
  have pubForm:=publication_positive_reads p c copyB copyForm
  have firstForm : ReadEvents (PositiveReadAt p c) loadA.events:=by
    rw [validA.nextState,dataAEq]
    exact a_matrix_positive_reads p c sliceIndex published pubClock pubForm
  have secondForm : ReadEvents (PositiveReadAt p c) loadB.events:=by
    rw [validB.nextState,dataBEq]
    exact b_matrix_positive_reads p c sliceIndex loadA aClock firstForm
  have productForm : ReadEvents (PositiveReadAt p c) product.events:=by
    rw [validMma.2.2.2.2.2.2]
    exact mma_positive_reads p c d loadB secondForm
  change ReadEvents (PositiveReadAt p c) (runState p profile thread O (index+15)).events
  rw [runTail]
  exact tail_positive_reads p c product a b counter productForm


theorem actual_k_positive_reads (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    ∀ count,count≤p.k.toNat/16 →
      ReadEvents (PositiveReadAt p c) (runState p profile c.thread (chosenOracle p c tail) (75+15*count)).events := by
  intro count
  induction count with
  | zero=>
    intro _
    have runEntry : runState p profile c.thread (chosenOracle p c tail) 75=entry p c.thread:=by
      unfold chosenOracle
      exact actual_entry p profile c.thread _ c.active
    simp only [Nat.mul_zero,Nat.add_zero,runEntry]
    exact entry_positive_reads p c
  | succ count ih=>
    intro bound
    exact actual_slice_positive_reads p profile c tail count (by omega) (ih (by omega))

theorem actual_full_k_positive_reads (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    ReadEvents (PositiveReadAt p c) (runState p profile c.thread (chosenOracle p c tail) (75+15*(p.k.toNat/16))).events :=
  actual_k_positive_reads p profile c tail _ le_rfl

#print axioms actual_slice_positive_reads
#print axioms actual_k_positive_reads
end AmpereTiledMatmul.Witness
