import Kernels.AmpereTiledMatmul.NativeLoopTailFrameProof
import Kernels.AmpereTiledMatmul.MatrixRowFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- One actual active K iteration in the enlarged environment. The next
accumulator is obtained from its actual successful MMA; no expected matrix
values or old-layout acceptance are assumed. Row provenance is preserved
from the actual operand registers, independently of memory consistency. -/
theorem actual_iteration_registers_and_rows (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runNative p profile thread larger O steps).status=.exited)
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState) (hstart : runNative p profile thread larger O index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (active : loopInactive counter inputs.k=false) :
    ∃ (next : MachineState) (nextAccumulator : Fin 4 → ℝ),
      runNative p profile thread larger O (index+15)=next ∧
      next.pc=75 ∧ next.status=.running ∧
      LoopRegisters p thread inputs (a+32) (b+32) (counter+16) nextAccumulator next ∧
      (ActualMatrixRows p thread s → ActualMatrixRows p thread next) := by
  let guarded:=loopGuarded s counter inputs.k
  have runGuard:=loop_guard_at_visit p larger profile thread O index inputs a b counter accumulator s
    regs hstart hpc hs
  have guardFrame:=loop_guard_control s counter inputs.k
  have guardPC : guarded.pc=77 := by
    rw [guardFrame.2.2.2.2 active,hpc]
  have guardStatus : guarded.status=.running:=guardFrame.1.trans hs
  have guardRegs : LoopRegisters p thread inputs a b counter accumulator guarded:=
    LoopRegisters.after_guard p thread inputs a b counter accumulator s regs
  obtain ⟨copyA,copyB,readA,readB,writeA,writeB,queryA,queryB,runCopyA,runCopyB,dataA,dataB,
    copyEvents,copyQuery,copyRegs,copyStatus,copyPC,copyInstruction⟩:=
    two_actual_loop_copies p larger extension profile thread O steps (index+2) hexit
      inputs a b counter accumulator guarded runGuard guardPC guardStatus guardRegs
  change runNative p profile thread larger O (index+4)=copyB at runCopyB
  have copyEndPC : copyB.pc=79:=by rw [copyPC,guardPC]
  have copyEndStatus : copyB.status=.running:=copyStatus.trans guardStatus
  have copyEndRegs : LoopRegisters p thread inputs a b counter accumulator copyB:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator guarded copyB guardRegs copyRegs
  let published:=copyPublished p thread copyB
  have runPublished:=loop_publication_at_visit p larger profile thread O (index+4) copyB
    runCopyB copyEndPC copyEndStatus
  change runNative p profile thread larger O (index+7)=published at runPublished
  have publishFrame:=publication_control_frame p thread copyB
  have publishPC : published.pc=82:=by rw [publishFrame.1,copyEndPC]
  have publishStatus : published.status=.running:=publishFrame.2.2.1.trans copyEndStatus
  have publishRegs : LoopRegisters p thread inputs a b counter accumulator published:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator copyB published copyEndRegs
      publishFrame.2.2.2.2
  obtain ⟨loadA,loadB,dA,dB,runLoadA,runLoadB,validA,validB,_,_,loadBPC,_,loadBStatus,_⟩:=
    two_actual_matrix_loads p larger profile thread O steps (index+7)
      hexit published runPublished publishPC publishStatus
  change runNative p profile thread larger O (index+9)=loadB at runLoadB
  have loadBPC84 : loadB.pc=84:=by rw [loadBPC,publishPC]
  have loadBRunning : loadB.status=.running:=loadBStatus.trans publishStatus
  obtain ⟨product,d,runProduct,validMma,productPC,_,productStatus,_,_⟩:=
    actual_mma_at_visit p larger profile thread O steps (index+9)
      hexit loadB runLoadB loadBPC84 loadBRunning
  change runNative p profile thread larger O (index+10)=product at runProduct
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
  have runTail:=actual_loop_tail p larger profile thread O (index+10) product a b counter
    runProduct productPC85 productRunning regsProduct.aSource regsProduct.bSource regsProduct.counter
  change runNative p profile thread larger O (index+15)=tailPrefix p thread product a b counter 4 at runTail


  have rowAddresses:=actual_matrix_load_row_addresses p larger extension thread O inputs a b counter accumulator published loadA loadB
    publishRegs dA dB validA validB
  have pcA : loadA.pc=83:=by
    rw [validA.nextState,(load_a_control p thread dA published).1,publishPC]
  have actualA : ActualMatrixRow p thread (dA.record published):=
    Or.inl ⟨publishPC,rfl,rfl,rfl,rowAddresses.1⟩
  have actualB : ActualMatrixRow p thread (dB.record loadA):=
    Or.inr ⟨pcA,rfl,rfl,rfl,rowAddresses.2⟩
  have preserveRows (old : ActualMatrixRows p thread s) :
      ActualMatrixRows p thread (tailPrefix p thread product a b counter 4) := by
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
    exact matrix_rows_tail p thread product a b counter productRows
  have tailControl:=tail_prefix_control p thread product a b counter 4 (by decide)
  refine ⟨tailPrefix p thread product a b counter 4,d.result,runTail,
    (tail_result_registers p thread product a b counter).1,
    tailControl.1.trans productRunning,?_,preserveRows⟩
  exact LoopRegisters.after_tail p thread inputs a b counter d.result product regsProduct

#print axioms actual_iteration_registers_and_rows
end AmpereTiledMatmul.NativeFrame
