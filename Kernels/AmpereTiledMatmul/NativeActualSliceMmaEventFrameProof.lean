import Kernels.AmpereTiledMatmul.NativeGraphMmaInventoryFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Each real active source slice has its actual MMA event at the exact
source clock, together with its successful data and real input/output states. -/
theorem consistent_actual_slice_mma_event (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (matrixA : Matrix p.m.toNat p.k.toNat) (matrixB : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial matrixA matrixB) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (tileActive : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ (input output : MachineState) (d : MachineState.MmaData) (id : Nat),
      runNative p profile thread larger (e.execution.oracle thread) (84+15*slice)=input ∧
      runNative p profile thread larger (e.execution.oracle thread) (85+15*slice)=output ∧
      d.valid input output (geometry p) thread (e.execution.oracle thread) mmaInstruction ∧
      input.instruction=85+15*slice ∧
      (w.graph e).mma16816? id=some
        (⟨(geometry p).threadId thread,85+15*slice,0,0⟩,d.record input mmaInstruction) := by
  obtain ⟨entry,runEntry,entryPC,entryStatus,entryRegs,_⟩:=
    actual_active_entry p larger extension profile thread (e.execution.oracle thread) tileActive
  obtain ⟨s,accumulator,hstart,hpc,hs,regs,_⟩:=
    actual_active_history p larger extension profile thread (e.execution.oracle thread)
      (e.execution.steps thread) 75 (complete thread)
      (launchReadParams p) _ _ 0 (fun _=>0) entry runEntry entryPC entryStatus entryRegs slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  have hstart := (completed_consistent_run_eq p profile initial matrixA matrixB pre larger extension e complete w constraints
    thread (75+15*slice)).trans hstart
  have oldExit := original_complete p profile initial matrixA matrixB pre larger extension e complete w constraints thread
  let index:=75+15*slice
  let inputs:=launchReadParams p
  let a:=pointerAt (aCopySource p thread p.n p.k p.a) slice
  let b:=pointerAt (bCopySource p thread p.n p.k p.b) slice
  let counter:=counterAt 0 slice
  have active : loopInactive counter inputs.k=false:=loop_active_before_tiles p.k slice before
  let O:=e.execution.oracle thread
  have hexit : (runState p profile thread O (e.execution.steps thread)).status=.exited:=oldExit
  let guarded:=loopGuarded s counter inputs.k
  have runGuard:=AmpereTiledMatmul.loop_guard_at_visit p profile thread O index inputs a b counter accumulator s
    regs hstart hpc hs
  have guardFrame:=loop_guard_control s counter inputs.k
  have guardPC : guarded.pc=77 := by
    rw [guardFrame.2.2.2.2 active,hpc]
  have guardStatus : guarded.status=.running:=guardFrame.1.trans hs
  have guardRegs : LoopRegisters p thread inputs a b counter accumulator guarded:=
    LoopRegisters.after_guard p thread inputs a b counter accumulator s regs
  obtain ⟨copyA,copyB,readA,readB,writeA,writeB,queryA,queryB,runCopyA,runCopyB,dataA,dataB,
    copyEvents,copyQuery,copyRegs,copyStatus,copyPC,copyInstruction⟩:=
    AmpereTiledMatmul.two_actual_loop_copies p profile thread O (e.execution.steps thread) (index+2) hexit
      inputs a b counter accumulator guarded runGuard guardPC guardStatus guardRegs
  change runState p profile thread O (index+4)=copyB at runCopyB
  have copyEndPC : copyB.pc=79:=by rw [copyPC,guardPC]
  have copyEndStatus : copyB.status=.running:=copyStatus.trans guardStatus
  have copyEndRegs : LoopRegisters p thread inputs a b counter accumulator copyB:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator guarded copyB guardRegs copyRegs
  let published:=copyPublished p thread copyB
  have runPublished:=AmpereTiledMatmul.loop_publication_at_visit p profile thread O (index+4) copyB
    runCopyB copyEndPC copyEndStatus
  change runState p profile thread O (index+7)=published at runPublished
  have publishFrame:=publication_control_frame p thread copyB
  have publishPC : published.pc=82:=by rw [publishFrame.1,copyEndPC]
  have publishStatus : published.status=.running:=publishFrame.2.2.1.trans copyEndStatus
  have publishRegs : LoopRegisters p thread inputs a b counter accumulator published:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator copyB published copyEndRegs
      publishFrame.2.2.2.2
  obtain ⟨loadA,loadB,dA,dB,runLoadA,runLoadB,validA,validB,_,_,loadBPC,loadBClock,loadBStatus,_⟩:=
    AmpereTiledMatmul.two_actual_matrix_loads p profile thread O (e.execution.steps thread) (index+7)
      hexit published runPublished publishPC publishStatus
  change runState p profile thread O (index+9)=loadB at runLoadB
  have loadBPC84 : loadB.pc=84:=by rw [loadBPC,publishPC]
  have loadBRunning : loadB.status=.running:=loadBStatus.trans publishStatus
  obtain ⟨product,d,runProduct,validMma,productPC,_,productStatus,_,_⟩:=
    AmpereTiledMatmul.actual_mma_at_visit p profile thread O (e.execution.steps thread) (index+9)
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
  have runTail:=AmpereTiledMatmul.actual_loop_tail p profile thread O (index+10) product a b counter
    runProduct productPC85 productRunning regsProduct.aSource regsProduct.bSource regsProduct.counter
  change runState p profile thread O (index+15)=tailPrefix p thread product a b counter 4 at runTail



  have stillRunning : (runState p profile thread O index).status=.running:=by rw [hstart];exact hs
  have startClock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p)
    O program_admitted index stillRunning
  change (runState p profile thread O index).instruction=index+1 at startClock
  rw [hstart] at startClock
  have mmaClock : loadB.instruction=85+15*slice:=by
    rw [loadBClock,publishFrame.2.1,copyInstruction,guardFrame.2.2.1,startClock]
    dsimp only [index]
    omega

  have inputTime : index+9=84+15*slice:=by dsimp only [index];omega
  have outputTime : index+10=85+15*slice:=by dsimp only [index];omega
  rw [inputTime] at runLoadB
  rw [outputTime] at runProduct
  have outputBound : 85+15*slice≤e.execution.steps thread:=by
    have bound:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
      O (e.execution.steps thread) (85+15*slice) oldExit (by
        change (runState p profile thread O (85+15*slice)).status=.running
        rw [runProduct];exact productRunning)
    omega
  have actualInput := (completed_consistent_run_eq p profile initial matrixA matrixB pre larger extension e complete w constraints
    thread (84+15*slice)).symm.trans runLoadB
  have actualProduct := (completed_consistent_run_eq p profile initial matrixA matrixB pre larger extension e complete w constraints
    thread (85+15*slice)).symm.trans runProduct
  have admitted:=extended_kernel_admitted p profile initial matrixA matrixB pre larger extension
  let event : Event SymbolicByte:=⟨.program ⟨(geometry p).threadId thread,loadB.instruction,0,0⟩,
    .mma16816 (d.record loadB mmaInstruction)⟩
  have member : event∈product.events:=by
    rw [validMma.2.2.2.2.2.2,d.emitted_event]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨id,actual⟩:=observed_event_of_prefix e admitted thread (85+15*slice) outputBound product actualProduct event member
  have eventHere : (w.graph e).event? id=some event:=actual w.rf w.co w.sc
  refine ⟨loadB,product,d,id,actualInput,actualProduct,validMma,mmaClock,?_⟩
  simp [ExecutionGraph.mma16816?,eventHere,event,mmaClock]

#print axioms consistent_actual_slice_mma_event
end AmpereTiledMatmul.NativeFrame
