import Kernels.AmpereTiledMatmul.WitnessSharedReadBytesProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Actual data-write IDs and actual successful payload constructors,
positively recovered from this same full observed execution. -/
theorem actual_source_copy_data (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (sliceIndex : Fin (p.k.toNat/16)) (w : ConsistencyWitness) :
    ∃ (writeA writeB : MemoryAccess SymbolicByte) (idA idB : Nat),
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
        ((sharedACopy p c.thread).setWidth 64) (aPayload p c sliceIndex) 16=.ok writeA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
        ((sharedBCopy p c.thread).setWidth 64) (bPayload p c sliceIndex) 8=.ok writeB ∧
      (w.graph (observed p profile c.initial c.a c.b c.pre)).event? idA=some
        ⟨.asynchronous ((geometry p).threadId c.thread) (78+15*sliceIndex.val) 0 1,
          .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,none,some writeA⟩⟩ ∧
      (w.graph (observed p profile c.initial c.a c.b c.pre)).event? idB=some
        ⟨.asynchronous ((geometry p).threadId c.thread) (79+15*sliceIndex.val) 0 1,
          .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,none,some writeB⟩⟩ := by
  let slice:=sliceIndex.val
  have before : slice<p.k.toNat/16:=sliceIndex.isLt
  let tail:=defaultTail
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

  let e:=observed p profile c.initial c.a c.b c.pre
  have contextEq : (⟨c.initial,c.a,c.b,c.pre,c.thread,c.active⟩ : ActiveInput p)=c:=by cases c;rfl
  have oracleEq : e.execution.oracle thread=O:=by
    simp only [e,observed,execution,thread,O,tail,c.active,↓reduceDIte,contextEq]
  have stepsEq : e.execution.steps thread=96+15*(p.k.toNat/16):=by
    change (if tileInactive p thread p.m p.n then 21 else 96+15*(p.k.toNat/16))=_
    rw [c.active]
    rfl

  have guardQuery : guarded.query=26*slice:=by
    rw [guardFrame.2.1,boundary.query]
  obtain ⟨canonicalReadA,canonicalWriteA,_,_,evalA⟩:=
    eval_a_copy p c tail sliceIndex guarded counter accumulator guardRegs guardQuery
  have canonicalRunA:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O
    (index+2) guarded _ (.cpAsync copyAInstruction) runGuard guardStatus
    (by rw [guardPC];exact copy_a_source_fetch) evalA
  have firstEq:=runCopyA.symm.trans canonicalRunA
  have firstQuery : copyA.query=1+26*slice:=by
    rw [firstEq]
    change guarded.query+1=1+26*slice
    rw [guardQuery];omega
  obtain ⟨_,_,_,madeA⟩:=a_actual_copy_payload p c tail sliceIndex guarded readA writeA queryA guardQuery dataA
  obtain ⟨_,_,_,madeB⟩:=b_actual_copy_payload p c tail sliceIndex copyA readB writeB queryB firstQuery dataB
  have reached : runState p profile thread (e.execution.oracle thread) (index+4)=copyB:=by
    rw [oracleEq];exact runCopyB
  have bound : index+4≤e.execution.steps thread:=by
    rw [stepsEq]
    dsimp only [index]
    have before:=sliceIndex.isLt
    omega
  obtain ⟨_,effectA,_,_,actualA,_,_⟩:=
    observed_copy_issue_write p profile c.initial e w (kernel_admitted p profile c.initial c.a c.b c.pre)
      thread (index+4) copyB bound reached guarded.instruction readA writeA (by
        intro event member
        rw [copyEvents]
        exact List.mem_append_left _ (List.mem_append_right _ member))
  obtain ⟨_,effectB,_,_,actualB,_,_⟩:=
    observed_copy_issue_write p profile c.initial e w (kernel_admitted p profile c.initial c.a c.b c.pre)
      thread (index+4) copyB bound reached (guarded.instruction+1) readB writeB (by
        intro event member
        rw [copyEvents]
        exact List.mem_append_right _ member)
  have guardClock : guarded.instruction=78+15*slice:=by
    rw [guardFrame.2.2.1,boundary.clock];omega
  have secondClock : guarded.instruction+1=79+15*slice:=by rw [guardClock];omega
  exact ⟨writeA,writeB,effectA,effectB,madeA,madeB,
    by simpa only [guardClock] using actualA,
    by simpa only [secondClock] using actualB⟩

#print axioms actual_source_copy_data
end AmpereTiledMatmul.Witness
