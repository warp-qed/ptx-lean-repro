import Kernels.AmpereTiledMatmul.NativeActualMatrixEventFrameProof
import Kernels.AmpereTiledMatmul.NativeSliceCopyDataFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- All control IDs, dynamic clocks, successful data and actual read events
of an arbitrary original-Pre source slice, in one common execution graph. -/
theorem consistent_actual_slice_matrix_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (matrixA : Matrix p.m.toNat p.k.toNat) (matrixB : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial matrixA matrixB) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (tileActive : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ (published loadA loadB : MachineState)
      (dA : MachineState.LdMatrixData loadAInstruction) (dB : MachineState.LdMatrixData loadBInstruction)
      (controlA controlB : Nat),
      runNative p profile thread larger (e.execution.oracle thread) (82+15*slice)=published ∧
      runNative p profile thread larger (e.execution.oracle thread) (83+15*slice)=loadA ∧
      runNative p profile thread larger (e.execution.oracle thread) (84+15*slice)=loadB ∧
      dA.Valid published loadA (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      dB.Valid loadA loadB (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      published.pc=82 ∧ loadA.pc=83 ∧
      published.instruction=83+15*slice ∧ loadA.instruction=84+15*slice ∧
      (w.graph e).ldMatrix? controlA=some
        (⟨(geometry p).threadId thread,published.instruction,0,0⟩,dA.record published) ∧
      (w.graph e).ldMatrix? controlB=some
        (⟨(geometry p).threadId thread,loadA.instruction,0,0⟩,dB.record loadA) ∧
      (∀ i,∃ id,(w.graph e).event? id=some (dA.readEvent published (geometry p) thread i) ∧
        (dA.accesses i).footprint.size=2 ∧
        (dA.accesses i).footprint.space=.shared ((geometry p).threadId thread).cta) ∧
      (∀ i,∃ id,(w.graph e).event? id=some (dB.readEvent loadA (geometry p) thread i) ∧
        (dB.accesses i).footprint.size=2 ∧
        (dB.accesses i).footprint.space=.shared ((geometry p).threadId thread).cta) := by
  obtain ⟨entry,runEntry,entryPC,entryStatus,entryRegs,_⟩:=
    actual_active_entry p larger extension profile thread (e.execution.oracle thread) tileActive
  obtain ⟨s,accumulator,hstart,hpc,hs,regs,_⟩:=
    actual_active_history p larger extension profile thread (e.execution.oracle thread)
      (e.execution.steps thread) 75 (complete thread)
      (launchReadParams p) _ _ 0 (fun _=>0) entry runEntry entryPC entryStatus entryRegs slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  have oldStart := (completed_consistent_run_eq p profile initial matrixA matrixB pre larger extension e complete w constraints
    thread (75+15*slice)).trans hstart
  have oldExit := original_complete p profile initial matrixA matrixB pre larger extension e complete w constraints thread
  have admitted := extended_kernel_admitted p profile initial matrixA matrixB pre larger extension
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
    regs oldStart hpc hs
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
  obtain ⟨loadA,loadB,dA,dB,runLoadA,runLoadB,validA,validB,_,_,loadBPC,_,loadBStatus,_⟩:=
    AmpereTiledMatmul.two_actual_matrix_loads p profile thread O (e.execution.steps thread) (index+7)
      hexit published runPublished publishPC publishStatus
  change runState p profile thread O (index+9)=loadB at runLoadB

  change runState p profile thread O (index+8)=loadA at runLoadA
  have pcA : loadA.pc=83:=by
    rw [validA.nextState,(load_a_control p thread dA published).1,publishPC]
  have stillRunning : (runState p profile thread O index).status=.running:=by rw [oldStart];exact hs
  have startClock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p)
    O program_admitted index stillRunning
  change (runState p profile thread O index).instruction=index+1 at startClock
  rw [oldStart] at startClock
  have publishClock : published.instruction=83+15*slice:=by
    rw [publishFrame.2.1,copyInstruction,guardFrame.2.2.1,startClock]
    dsimp only [index]
    omega
  have loadAClock : loadA.instruction=84+15*slice:=by
    rw [validA.nextState]
    change published.instruction+1=84+15*slice
    rw [publishClock]
    omega
  have pubTime : index+7=82+15*slice:=by dsimp only [index];omega
  have aTime : index+8=83+15*slice:=by dsimp only [index];omega
  have bTime : index+9=84+15*slice:=by dsimp only [index];omega
  rw [pubTime] at runPublished
  rw [aTime] at runLoadA
  rw [bTime] at runLoadB
  have loadAStatus : loadA.status=.running:=by
    rw [validA.nextState]
    exact (load_a_control p thread dA published).2.2.1.trans publishStatus
  have boundA : 83+15*slice≤e.execution.steps thread:=by
    have := MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
      O (e.execution.steps thread) (83+15*slice) oldExit (by
        change (runState p profile thread O (83+15*slice)).status=.running
        rw [runLoadA];exact loadAStatus)
    omega
  have boundB : 84+15*slice≤e.execution.steps thread:=by
    have := MachineState.running_index_before_exit program (geometry p) thread profile (memory p)
      O (e.execution.steps thread) (84+15*slice) oldExit (by
        change (runState p profile thread O (84+15*slice)).status=.running
        rw [runLoadB];exact loadBStatus.trans publishStatus)
    omega
  have actualPublished := (completed_consistent_run_eq p profile initial matrixA matrixB pre larger extension e complete w constraints
    thread (82+15*slice)).symm.trans runPublished
  have nativeRunA := (completed_consistent_run_eq p profile initial matrixA matrixB pre larger extension e complete w constraints
    thread (83+15*slice)).symm.trans runLoadA
  have nativeRunB := (completed_consistent_run_eq p profile initial matrixA matrixB pre larger extension e complete w constraints
    thread (84+15*slice)).symm.trans runLoadB
  obtain ⟨controlA,actualA⟩:=observed_matrix_control_from_original_data p profile initial larger extension e w admitted thread
    (83+15*slice) published loadA loadAInstruction dA boundA nativeRunA validA
  obtain ⟨controlB,actualB⟩:=observed_matrix_control_from_original_data p profile initial larger extension e w admitted thread
    (84+15*slice) loadA loadB loadBInstruction dB boundB nativeRunB validB
  refine ⟨published,loadA,loadB,dA,dB,controlA,controlB,actualPublished,nativeRunA,nativeRunB,validA,validB,
    publishPC,pcA,publishClock,loadAClock,actualA,actualB,?_,?_⟩
  · intro i
    obtain ⟨id,here,_,_,size,space⟩:=observed_matrix_data_read_from_original_data p profile initial larger extension e w admitted thread
      (83+15*slice) published loadA loadAInstruction dA boundA nativeRunA validA i
    exact ⟨id,here,size,space⟩
  · intro i
    obtain ⟨id,here,_,_,size,space⟩:=observed_matrix_data_read_from_original_data p profile initial larger extension e w admitted thread
      (84+15*slice) loadA loadB loadBInstruction dB boundB nativeRunB validB i
    exact ⟨id,here,size,space⟩

#print axioms consistent_actual_slice_matrix_records
end AmpereTiledMatmul.NativeFrame
