import Kernels.AmpereTiledMatmul.NativeActualCopyReverseFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem actual_opcode_at_visit (p : Params) (larger : MemoryEnvironment)
    (profile : MachineProfile) (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runNative p profile thread larger O steps).status=.exited)
    (s next : MachineState) (run : runNative p profile thread larger O index=s)
    (runNext : runNative p profile thread larger O (index+1)=next)
    (running : s.status=.running) (op : Opcode) (fetch : program[s.pc]?=some ⟨none,op⟩) :
    s.evalOpcode (geometry p) thread profile larger O op=.ok next := by
  have currentRunning : (runNative p profile thread larger O index).status=.running:=by rw [run];exact running
  have bound:=MachineState.running_index_before_exit program (geometry p) thread profile larger O
    steps index hexit currentRunning
  obtain ⟨actual,eval,actualRun⟩:=MachineState.run_unconditional_opcode_success_of_exit program (geometry p)
    thread profile larger O steps index op hexit bound currentRunning (by
      change program[(runNative p profile thread larger O index).pc]?=_
      rw [run];exact fetch)
  have same : actual=next:=actualRun.symm.trans runNext
  change (runNative p profile thread larger O index).evalOpcode (geometry p) thread profile larger O op=.ok actual at eval
  rw [run,same] at eval
  exact eval

/-- Replay a whole actual enlarged K iteration in the original memory with
the SAME Oracle, data records, async events and matching witness. This does
not assume that the original run was complete or that MMA values are correct. -/
theorem actual_iteration_replay (p : Params) (c : Witness.ActiveInput p) (profile : MachineProfile)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile c.initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (slice : Fin (p.k.toNat/16)) (index : Nat) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile c.thread larger (e.execution.oracle c.thread) index=s)
    (hOriginal : runState p profile c.thread (e.execution.oracle c.thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p c.thread (launchReadParams p)
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
      (counterAt 0 slice.val) accumulator s) :
    runState p profile c.thread (e.execution.oracle c.thread) (index+15)=
      runNative p profile c.thread larger (e.execution.oracle c.thread) (index+15) := by
  let thread:=c.thread
  let O:=e.execution.oracle thread
  let steps:=e.execution.steps thread
  let inputs:=launchReadParams p
  let a:=pointerAt (aCopySource p thread p.n p.k p.a) slice.val
  let b:=pointerAt (bCopySource p thread p.n p.k p.b) slice.val
  let counter:=counterAt 0 slice.val
  have hexit : (runNative p profile thread larger O steps).status=.exited:=complete thread
  have active : loopInactive counter inputs.k=false:=loop_active_before_tiles p.k slice.val slice.isLt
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


  have originalGuard:=AmpereTiledMatmul.loop_guard_at_visit p profile thread O index inputs a b counter
    accumulator s regs hOriginal hpc hs
  have evalCopyA:=actual_opcode_at_visit p larger profile thread O steps (index+2) hexit
    guarded copyA runGuard runCopyA guardStatus (.cpAsync copyAInstruction) (by rw [guardPC];rfl)
  change guarded.evalCpAsync (geometry p) thread larger O copyAInstruction=.ok copyA at evalCopyA
  have pointers:=loop_copy_pointers p thread inputs a b counter accumulator guarded guardRegs
  have oldCopyA:=actual_a_copy_reverse p c slice larger extension O guarded copyA pointers.1 pointers.2.1 evalCopyA
  have originalCopyA:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (index+2)
    guarded copyA (.cpAsync copyAInstruction) originalGuard guardStatus (by rw [guardPC];rfl) oldCopyA
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,copyAPC,_,copyARegs,copyAStatus⟩:=
    MachineState.evalCpAsync_inputs_and_data_provenance guarded copyA (geometry p) thread larger O copyAInstruction evalCopyA
  have copyAPC78 : copyA.pc=78:=by rw [copyAPC,guardPC]
  have copyARunning : copyA.status=.running:=copyAStatus.trans guardStatus
  have copyAInvariant:=LoopRegisters.of_registers_eq p thread inputs a b counter accumulator guarded copyA guardRegs copyARegs
  have pointersB:=loop_copy_pointers p thread inputs a b counter accumulator copyA copyAInvariant
  have evalCopyB:=actual_opcode_at_visit p larger profile thread O steps (index+3) hexit
    copyA copyB runCopyA runCopyB copyARunning (.cpAsync copyBInstruction) (by rw [copyAPC78];rfl)
  change copyA.evalCpAsync (geometry p) thread larger O copyBInstruction=.ok copyB at evalCopyB
  have oldCopyB:=actual_b_copy_reverse p c slice larger extension O copyA copyB pointersB.2.2.1 pointersB.2.2.2 evalCopyB
  have originalCopyB:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (index+3)
    copyA copyB (.cpAsync copyBInstruction) originalCopyA copyARunning (by rw [copyAPC78];rfl) oldCopyB
  have originalPublished:=AmpereTiledMatmul.loop_publication_at_visit p profile thread O (index+4)
    copyB originalCopyB copyEndPC copyEndStatus
  have evalA:=MachineState.evalLdMatrix_of_data published loadA (geometry p) thread larger O loadAInstruction dA validA
  have oldA:=actual_matrix_opcode_reverse p profile c.initial larger extension c.pre.innerDivisible
    c.pre.fullWarps.2 e complete w constraints thread (index+7) published loadA runPublished publishStatus
    loadAInstruction (Or.inl ⟨rfl,publishPC⟩) (by rw [publishPC];rfl) evalA
  have originalA:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (index+7)
    published loadA (.ldMatrix loadAInstruction) originalPublished publishStatus (by rw [publishPC];rfl) oldA
  have loadAPC : loadA.pc=83:=by rw [validA.nextState,(load_a_control p thread dA published).1,publishPC]
  have loadAStatus : loadA.status=.running:=by
    rw [validA.nextState,(load_a_control p thread dA published).2.2.1];exact publishStatus
  have evalB:=MachineState.evalLdMatrix_of_data loadA loadB (geometry p) thread larger O loadBInstruction dB validB
  have oldB:=actual_matrix_opcode_reverse p profile c.initial larger extension c.pre.innerDivisible
    c.pre.fullWarps.2 e complete w constraints thread (index+8) loadA loadB runLoadA loadAStatus
    loadBInstruction (Or.inr ⟨rfl,loadAPC⟩) (by rw [loadAPC];rfl) evalB
  have originalB:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (index+8)
    loadA loadB (.ldMatrix loadBInstruction) originalA loadAStatus (by rw [loadAPC];rfl) oldB
  have originalProduct:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (index+9)
    loadB product (.mma16816 mmaInstruction) originalB loadBRunning (by rw [loadBPC84];rfl)
    (MachineState.evalMma16816_of_data loadB product (geometry p) thread O mmaInstruction d validMma)
  have originalTail:=AmpereTiledMatmul.actual_loop_tail p profile thread O (index+10) product a b counter
    originalProduct productPC85 productRunning regsProduct.aSource regsProduct.bSource regsProduct.counter
  exact originalTail.trans runTail.symm

#print axioms actual_iteration_replay
end AmpereTiledMatmul.NativeFrame
