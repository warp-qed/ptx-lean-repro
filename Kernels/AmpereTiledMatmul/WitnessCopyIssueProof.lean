import Kernels.AmpereTiledMatmul.WitnessAbsentProtocolProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The real source cp.async issue in the same actual complete graph;
needed to certify that every asynchronous effect has its actual issue. -/
theorem actual_source_copy_issue (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (sliceIndex : Fin (p.k.toNat/16)) (isB : Bool) :
    ∃ id,∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).asyncIssue? id=some
        (⟨(geometry p).threadId c.thread,(if isB then 79 else 78)+15*sliceIndex.val,0,0⟩,
          ⟨⟨(geometry p).threadId c.thread,(if isB then 79 else 78)+15*sliceIndex.val,0⟩,.group .copy⟩) := by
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
  let clock:=guarded.instruction+(if isB then 1 else 0)
  let issueEvent : Event SymbolicByte:=⟨.program ⟨(geometry p).threadId thread,clock,0,0⟩,
    .asyncIssue ⟨⟨(geometry p).threadId thread,clock,0⟩,.group .copy⟩⟩
  have member : issueEvent∈copyB.events:=by
    rw [copyEvents]
    cases isB with
    | false=>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_of_getElem? (cpAsyncEvents_issue ((geometry p).threadId thread)
          guarded.instruction readA writeA)))
    | true=>
      exact List.mem_append_right _
        (List.mem_of_getElem? (cpAsyncEvents_issue ((geometry p).threadId thread)
          (guarded.instruction+1) readB writeB))
  have reached : runState p profile thread (e.execution.oracle thread) (index+4)=copyB:=by
    rw [oracleEq]
    exact runCopyB
  have bound : index+4≤e.execution.steps thread:=by
    rw [stepsEq]
    dsimp only [index]
    have before:=sliceIndex.isLt
    omega
  have guardClock : guarded.instruction=78+15*slice:=by
    rw [guardFrame.2.2.1,boundary.clock]
    omega
  have clockEq : clock=(if isB then 79 else 78)+15*slice:=by
    dsimp only [clock]
    rw [guardClock]
    cases isB <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  obtain ⟨id,actual⟩:=observed_event_of_prefix e
    (kernel_admitted p profile c.initial c.a c.b c.pre) thread (index+4) bound copyB reached issueEvent member
  refine ⟨id,?_⟩
  intro rf co sc
  have here:=actual rf co sc
  change (e.toGraph rf co sc).asyncIssue? id=some
    (⟨(geometry p).threadId thread,(if isB then 79 else 78)+15*slice,0,0⟩,
      ⟨⟨(geometry p).threadId thread,(if isB then 79 else 78)+15*slice,0⟩,.group .copy⟩)
  simp only [ExecutionGraph.asyncIssue?,here,issueEvent,clockEq]

#print axioms actual_source_copy_issue
end AmpereTiledMatmul.Witness
