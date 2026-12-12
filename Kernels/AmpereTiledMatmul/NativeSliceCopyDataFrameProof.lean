import Kernels.AmpereTiledMatmul.NativeCopyValueTransportFrameProof
import Kernels.AmpereTiledMatmul.ActualAccessAllocationProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Actual per-slice data evidence and complete states are recovered with
the SAME Oracle. Original copy evidence is re-evaluated using the proved
original completion; original Consistent and numerical correctness are absent. -/
theorem actual_slice_copies (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ (copyStart afterA afterB : MachineState) (readA readB writeA writeB : MemoryAccess SymbolicByte)
      (queryA queryB : Nat),
      runNative p profile thread larger (e.execution.oracle thread) (77+15*slice)=copyStart ∧
      runNative p profile thread larger (e.execution.oracle thread) (78+15*slice)=afterA ∧
      runNative p profile thread larger (e.execution.oracle thread) (79+15*slice)=afterB ∧
      copyStart.CpAsyncDataEvidence (geometry p) thread (memory p) (e.execution.oracle thread)
        copyAInstruction (pointerAt (aCopySource p thread p.n p.k p.a) slice)
        ((sharedACopy p thread).setWidth 64) 16 (some readA) writeA queryA ∧
      afterA.CpAsyncDataEvidence (geometry p) thread (memory p) (e.execution.oracle thread)
        copyBInstruction (pointerAt (bCopySource p thread p.n p.k p.b) slice)
        ((sharedBCopy p thread).setWidth 64) 8 (some readB) writeB queryB ∧
      afterB.events=copyStart.events++
        cpAsyncEvents ((geometry p).threadId thread) copyStart.instruction (some readA) writeA++
        cpAsyncEvents ((geometry p).threadId thread) (copyStart.instruction+1) (some readB) writeB ∧
      (∀ physical value,readA.atPhysical (memory p).layout physical value → physical.allocation=0) ∧
      (∀ physical value,readB.atPhysical (memory p).layout physical value → physical.allocation=1) ∧
      afterB.status=.running ∧ copyStart.instruction=78+15*slice := by
  obtain ⟨s,runStart,pcStart,statusStart,regsStart,_⟩:=
    actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  obtain ⟨previous,accumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,_⟩:=
    actual_active_history p larger extension profile thread (e.execution.oracle thread) (e.execution.steps thread) 75 (complete thread)
      (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  let copyStart:=loopGuarded previous (counterAt 0 slice) p.k
  have runGuard:=loop_guard_at_visit p larger profile thread (e.execution.oracle thread)
    (75+15*slice) (launchReadParams p) _ _ (counterAt 0 slice)
    accumulator previous regsPrevious runPrevious pcPrevious statusPrevious
  have guardFrame:=loop_guard_control previous (counterAt 0 slice) p.k
  have loopActive:=loop_active_before_tiles p.k slice before
  have guardPC : copyStart.pc=77:=by rw [guardFrame.2.2.2.2 loopActive,pcPrevious]
  have guardStatus : copyStart.status=.running:=guardFrame.1.trans statusPrevious
  have guardRegs : LoopRegisters p thread (launchReadParams p)
      (pointerAt (aCopySource p thread p.n p.k p.a) slice)
      (pointerAt (bCopySource p thread p.n p.k p.b) slice)
      (counterAt 0 slice) accumulator copyStart:=
    LoopRegisters.after_guard p thread (launchReadParams p) _ _ _ accumulator previous regsPrevious
  have time : 75+15*slice+2=77+15*slice:=by omega
  rw [time] at runGuard
  have oldComplete : (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).status=.exited:=
    original_complete p profile initial a b pre larger extension e complete w constraints thread
  have oldRunGuard:=(completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (77+15*slice)).trans runGuard
  obtain ⟨afterA,afterB,readA,readB,writeA,writeB,queryA,queryB,runA,runB,dataA,dataB,events,
    queryFrame,registerFrame,statusFrame,pcFrame,instructionFrame⟩:=
    AmpereTiledMatmul.two_actual_loop_copies p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (77+15*slice) oldComplete (launchReadParams p) _ _ (counterAt 0 slice)
      accumulator copyStart oldRunGuard guardPC guardStatus guardRegs
  obtain ⟨payloadA,accessA,_,readEqA,_,_,allocationA⟩:=
    a_copy_read_allocation p initial a b pre thread active slice before copyStart
      (e.execution.oracle thread) readA writeA queryA dataA
  obtain ⟨payloadB,accessB,_,readEqB,_,_,allocationB⟩:=
    b_copy_read_allocation p initial a b pre thread active slice before afterA
      (e.execution.oracle thread) readB writeB queryB dataB
  rw [readEqA] at dataA events
  rw [readEqB] at dataB events
  have timeA : 77+15*slice+1=78+15*slice:=by omega
  have timeB : 77+15*slice+2=79+15*slice:=by omega
  rw [timeA] at runA
  rw [timeB] at runB
  change runState p profile thread (e.execution.oracle thread) (78+15*slice)=afterA at runA
  change runState p profile thread (e.execution.oracle thread) (79+15*slice)=afterB at runB
  rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints thread (78+15*slice)] at runA
  rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints thread (79+15*slice)] at runB
  have running : (runNative p profile thread larger (e.execution.oracle thread) (77+15*slice)).status=.running:=by
    rw [runGuard];exact guardStatus
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile larger
    (e.execution.oracle thread) program_admitted (77+15*slice) running
  change (runNative p profile thread larger (e.execution.oracle thread) (77+15*slice)).instruction=77+15*slice+1 at clock
  rw [runGuard] at clock
  change copyStart.instruction=77+15*slice+1 at clock
  exact ⟨copyStart,afterA,afterB,accessA,accessB,writeA,writeB,queryA,queryB,
    runGuard,runA,runB,dataA,dataB,events,allocationA,allocationB,statusFrame.trans guardStatus,by omega⟩

#print axioms actual_slice_copies
end AmpereTiledMatmul.NativeFrame
