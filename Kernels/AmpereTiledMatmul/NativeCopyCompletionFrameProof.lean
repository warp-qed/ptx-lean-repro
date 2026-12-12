import Kernels.AmpereTiledMatmul.NativeCopyCompletionEventFrameProof
import Kernels.AmpereTiledMatmul.CopyCompletionProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Real enlarged-run copy effects precede their real wait_group 0 in the
SAME actual graph. This is the source-level completion dependency needed
for mixed copy/ldmatrix ordering, not a new asynchronous semantics. -/
theorem actual_iteration_copy_completion (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (index : Nat)
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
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
  have hexit : (runNative p profile thread larger O (e.execution.steps thread)).status=.exited:=complete thread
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
    two_actual_loop_copies p larger extension profile thread O (e.execution.steps thread) (index+2) hexit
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

  have copyBefore : index+4≤e.execution.steps thread:=by
    have stillRunning : (runNative p profile thread larger O (index+4)).status=.running:=by
      rw [runCopyB];exact copyEndStatus
    exact Nat.le_of_lt (MachineState.running_index_before_exit program (geometry p) thread profile
      larger O (e.execution.steps thread) (index+4) hexit stillRunning)
  have publishBefore : index+7≤e.execution.steps thread:=by
    have stillRunning : (runNative p profile thread larger O (index+7)).status=.running:=by
      rw [runPublished];exact publishStatus
    exact Nat.le_of_lt (MachineState.running_index_before_exit program (geometry p) thread profile
      larger O (e.execution.steps thread) (index+7) hexit stillRunning)
  obtain ⟨issueA,effectA,issuedA,pointA,eventA,memoryA,effectOfA⟩:=
    observed_copy_issue_write p profile initial larger e w admitted thread (index+4) copyB copyBefore runCopyB
      guarded.instruction readA writeA (by
        intro event member
        rw [copyEvents]
        exact List.mem_append_left _ (List.mem_append_right _ member))
  obtain ⟨issueB,effectB,issuedB,pointB,eventB,memoryB,effectOfB⟩:=
    observed_copy_issue_write p profile initial larger e w admitted thread (index+4) copyB copyBefore runCopyB
      (guarded.instruction+1) readB writeB (by
        intro event member
        rw [copyEvents]
        exact List.mem_append_right _ member)
  obtain ⟨commit,wait,committed,commitPoint,waited,waitPoint⟩:=
    observed_copy_commit_wait p profile initial larger e w admitted thread (index+7) copyB publishBefore runPublished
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

#print axioms actual_iteration_copy_completion
end AmpereTiledMatmul.NativeFrame
