import Kernels.AmpereTiledMatmul.MatrixRowAddressProof
import Kernels.AmpereTiledMatmul.MatrixRowPrefixProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every real matrix-load control event in this actual K slice supplies the
row address computed by its own preserved source register frame. -/
theorem actual_slice_matrix_rows (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (matrixA : Matrix p.m.toNat p.k.toNat) (matrixB : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (tileActive : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16)
    (old : ActualMatrixRows p thread (runState p profile thread (e.execution.oracle thread) (75+15*slice))) :
    ActualMatrixRows p thread (runState p profile thread (e.execution.oracle thread) (75+15*(slice+1))) := by
  obtain ⟨entry,runEntry,entryPC,entryStatus,entryRegs⟩:=
    consistent_active_loop_entry p profile initial matrixA matrixB pre e consistent complete thread tileActive
  obtain ⟨s,accumulator,hstart,hpc,hs,regs,_⟩:=
    actual_active_history p profile initial e consistent.1 complete w constraints thread 75
      (launchReadParams p) _ _ 0 (fun _=>0) entry runEntry entryPC entryStatus entryRegs slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  let index:=75+15*slice
  let inputs:=launchReadParams p
  let a:=pointerAt (aCopySource p thread p.n p.k p.a) slice
  let b:=pointerAt (bCopySource p thread p.n p.k p.b) slice
  let counter:=counterAt 0 slice
  have active : loopInactive counter inputs.k=false:=loop_active_before_tiles p.k slice before
  rw [hstart] at old
  let O:=e.execution.oracle thread
  have hexit : (runState p profile thread O (e.execution.steps thread)).status=.exited:=complete thread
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
    two_actual_loop_copies p profile thread O (e.execution.steps thread) (index+2) hexit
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
  obtain ⟨loadA,loadB,dA,dB,runLoadA,runLoadB,validA,validB,_,_,loadBPC,_,loadBStatus,_⟩:=
    two_actual_matrix_loads p profile thread O (e.execution.steps thread) (index+7)
      hexit published runPublished publishPC publishStatus
  change runState p profile thread O (index+9)=loadB at runLoadB
  have loadBPC84 : loadB.pc=84:=by rw [loadBPC,publishPC]
  have loadBRunning : loadB.status=.running:=loadBStatus.trans publishStatus
  obtain ⟨product,d,runProduct,validMma,productPC,_,productStatus,_,_⟩:=
    actual_mma_at_visit p profile thread O (e.execution.steps thread) (index+9)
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


  have rowAddresses:=actual_matrix_load_row_addresses p thread O inputs a b counter accumulator published loadA loadB
    publishRegs dA dB validA validB
  have pcA : loadA.pc=83:=by
    rw [validA.nextState,(load_a_control p thread dA published).1,publishPC]
  have actualA : ActualMatrixRow p thread (dA.record published):=
    Or.inl ⟨publishPC,rfl,rfl,rfl,rowAddresses.1⟩
  have actualB : ActualMatrixRow p thread (dB.record loadA):=
    Or.inr ⟨pcA,rfl,rfl,rfl,rowAddresses.2⟩
  have guardRows:=matrix_rows_events_eq p thread s guarded old guardFrame.2.2.2.1
  have copyRows:=matrix_rows_copy_events p thread guarded copyB readA readB writeA writeB guardRows copyEvents
  have publishRows:=matrix_rows_publication p thread copyB copyRows
  have firstRows : ActualMatrixRows p thread loadA:=by
    rw [validA.nextState]
    exact matrix_rows_ldMatrix p thread loadAInstruction dA published publishRows actualA
  have secondRows : ActualMatrixRows p thread loadB:=by
    rw [validB.nextState]
    exact matrix_rows_ldMatrix p thread loadBInstruction dB loadA firstRows actualB
  have productRows : ActualMatrixRows p thread product:=by
    rw [validMma.2.2.2.2.2.2]
    exact matrix_rows_mma p thread mmaInstruction d loadB secondRows
  have time : 75+15*(slice+1)=index+15:=by dsimp only [index];omega
  rw [time,runTail]
  exact matrix_rows_tail p thread product a b counter productRows

#print axioms actual_slice_matrix_rows
end AmpereTiledMatmul.Verification
