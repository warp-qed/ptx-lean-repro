import Kernels.AmpereTiledMatmul.AccessAllocationProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The allocation facts concern the two actual cp.async data events in every
actual K slice, not an independent address calculation or chosen oracle. -/
theorem consistent_actual_slice_copies (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ (copyStart afterA afterB : MachineState) (readA readB writeA writeB : MemoryAccess SymbolicByte)
      (queryA queryB : Nat),
      runState p profile thread (e.execution.oracle thread) (77+15*slice)=copyStart ∧
      runState p profile thread (e.execution.oracle thread) (78+15*slice)=afterA ∧
      runState p profile thread (e.execution.oracle thread) (79+15*slice)=afterB ∧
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
      (∀ physical value,readB.atPhysical (memory p).layout physical value → physical.allocation=1) := by
  obtain ⟨s,runStart,pcStart,statusStart,regsStart⟩:=
    consistent_active_loop_entry p profile initial a b pre e consistent complete thread active
  obtain ⟨previous,accumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,_⟩:=
    actual_active_history p profile initial e consistent.1 complete w constraints thread 75
      (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  let copyStart:=loopGuarded previous (counterAt 0 slice) p.k
  have runGuard:=loop_guard_at_visit p profile thread (e.execution.oracle thread)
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
  obtain ⟨afterA,afterB,readA,readB,writeA,writeB,queryA,queryB,runA,runB,dataA,dataB,events,_⟩:=
    two_actual_loop_copies p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (77+15*slice) (complete thread) (launchReadParams p) _ _ (counterAt 0 slice)
      accumulator copyStart runGuard guardPC guardStatus guardRegs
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
  exact ⟨copyStart,afterA,afterB,accessA,accessB,writeA,writeB,queryA,queryB,
    runGuard,runA,runB,dataA,dataB,events,allocationA,allocationB⟩

/-- Each of the four actual output store events resolves only to C, after the
same complete original full-K trace. Accumulator product identification remains
a distinct memory-value proof obligation. -/
theorem consistent_actual_output_allocations (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ i : Fin 4,∃ access : MemoryAccess SymbolicByte,
      runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val+1)=
        ((runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val)).emitMemory
          (geometry p) thread
          ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance ∧
      ∀ physical value,access.atPhysical (memory p).layout physical value → physical.allocation=2 := by
  obtain ⟨last,_,_,data,_⟩:=
    consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  intro i
  exact output_store_allocation p initial a b pre thread active last i _ _ (data i)

#print axioms consistent_actual_slice_copies
#print axioms consistent_actual_output_allocations
end AmpereTiledMatmul.Verification
