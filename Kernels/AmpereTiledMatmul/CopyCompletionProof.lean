import Kernels.AmpereTiledMatmul.CopyCompletionEventProof
import Common.PTX.MemoryModel.Protocols.CopyOrdering

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A real cp.async effect is completed by the real full wait after a real
commit. The existing first-commit rank law supplies requiredGroup. -/
theorem actual_copy_effect_completed (g : ExecutionGraph SymbolicByte)
    (issuer : ThreadId) (instruction commitInstruction : Nat)
    (issue effect commit wait : Nat) (write : MemoryAccess SymbolicByte)
    (issued : g.asyncIssue? issue=some (⟨issuer,instruction,0,0⟩,
      ⟨⟨issuer,instruction,0⟩,.group .copy⟩))
    (issuePoint : g.programPoint issue=some ⟨issuer,instruction,0,0⟩)
    (effectOf : g.asyncEffectOf issue effect)
    (memory : g.memory? effect=some
      ⟨.gpuThread issuer,.store,⟨.weak,none,.generic⟩,none,some write⟩)
    (committed : g.isCommit commit .copy)
    (commitPoint : g.programPoint commit=some ⟨issuer,commitInstruction,0,0⟩)
    (waited : g.asyncWait? wait=some
      (⟨issuer,commitInstruction+1,0,0⟩,⟨.copy,0,.full⟩))
    (waitPoint : g.programPoint wait=some ⟨issuer,commitInstruction+1,0,0⟩)
    (earlier : instruction<commitInstruction) :
    g.copyGroupCompletionOrder effect wait := by
  have issueCommit : g.po issue commit :=
    ⟨_,_,issuePoint,commitPoint,rfl,Or.inl earlier⟩
  have commitWait : g.po commit wait :=
    ⟨_,_,commitPoint,waitPoint,rfl,Or.inl (by change commitInstruction<commitInstruction+1;omega)⟩
  have required:=g.required_group_zero_of_commit issue wait commit _ _ _ _
    issued waited rfl rfl committed issueCommit commitWait
  exact ⟨⟨issue,_,_,_,required,effectOf,waited,memory,Or.inl rfl⟩,_,_,waited,rfl⟩

/-- Both actual shared-memory data writes in an active iteration precede
its actual wait_group 0. No ordering between independent copies is assumed. -/
theorem actual_iteration_copy_completion (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (index : Nat)
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (active : loopInactive counter inputs.k=false) :
    ∃ (writeA writeB : MemoryAccess SymbolicByte) (effectA effectB wait : Nat),
      (w.graph e).event? effectA=some
        ⟨.asynchronous ((geometry p).threadId thread) (s.instruction+2) 0 1,
         .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some writeA⟩⟩ ∧
      (w.graph e).event? effectB=some
        ⟨.asynchronous ((geometry p).threadId thread) (s.instruction+3) 0 1,
         .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some writeB⟩⟩ ∧
      (w.graph e).copyGroupCompletionOrder effectA wait ∧
      (w.graph e).copyGroupCompletionOrder effectB wait ∧
      (w.graph e).asyncWait? wait=some
        (⟨(geometry p).threadId thread,s.instruction+5,0,0⟩,⟨.copy,0,.full⟩) := by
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

  have copyBefore : index+4≤e.execution.steps thread:=by
    have stillRunning : (runState p profile thread O (index+4)).status=.running:=by
      rw [runCopyB];exact copyEndStatus
    exact Nat.le_of_lt (MachineState.running_index_before_exit program (geometry p) thread profile
      (memory p) O (e.execution.steps thread) (index+4) hexit stillRunning)
  have publishBefore : index+7≤e.execution.steps thread:=by
    have stillRunning : (runState p profile thread O (index+7)).status=.running:=by
      rw [runPublished];exact publishStatus
    exact Nat.le_of_lt (MachineState.running_index_before_exit program (geometry p) thread profile
      (memory p) O (e.execution.steps thread) (index+7) hexit stillRunning)
  obtain ⟨issueA,effectA,issuedA,pointA,eventA,memoryA,effectOfA⟩:=
    observed_copy_issue_write p profile initial e w admitted thread (index+4) copyB copyBefore runCopyB
      guarded.instruction readA writeA (by
        intro event member
        rw [copyEvents]
        exact List.mem_append_left _ (List.mem_append_right _ member))
  obtain ⟨issueB,effectB,issuedB,pointB,eventB,memoryB,effectOfB⟩:=
    observed_copy_issue_write p profile initial e w admitted thread (index+4) copyB copyBefore runCopyB
      (guarded.instruction+1) readB writeB (by
        intro event member
        rw [copyEvents]
        exact List.mem_append_right _ member)
  obtain ⟨commit,wait,committed,commitPoint,waited,waitPoint⟩:=
    observed_copy_commit_wait p profile initial e w admitted thread (index+7) copyB publishBefore runPublished
  have completedA:=actual_copy_effect_completed (w.graph e) ((geometry p).threadId thread)
    guarded.instruction copyB.instruction issueA effectA commit wait writeA issuedA pointA effectOfA memoryA
    committed commitPoint waited waitPoint (by rw [copyInstruction];omega)
  have completedB:=actual_copy_effect_completed (w.graph e) ((geometry p).threadId thread)
    (guarded.instruction+1) copyB.instruction issueB effectB commit wait writeB issuedB pointB effectOfB memoryB
    committed commitPoint waited waitPoint (by rw [copyInstruction];omega)
  have guardClock : guarded.instruction=s.instruction+2:=guardFrame.2.2.1
  refine ⟨writeA,writeB,effectA,effectB,wait,?_,?_,completedA,completedB,?_⟩
  · simpa only [guardClock] using eventA
  · simpa only [guardClock,Nat.add_assoc] using eventB
  · simpa only [copyInstruction,guardClock,Nat.add_assoc] using waited

#print axioms actual_copy_effect_completed
#print axioms actual_iteration_copy_completion
end AmpereTiledMatmul.Verification
