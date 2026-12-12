import Kernels.AmpereTiledMatmul.NativeGraphSharedWriteSourceProof
import Kernels.AmpereTiledMatmul.CopyCompletionEventProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Native allocation extension preserves the source admission checks,
without dropping any geometry, instruction or address-window obligation. -/
theorem extended_kernel_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger) :
    KernelAdmitted (extendedKernel p profile initial larger) := by
  have original:=kernel_admitted p profile initial a b pre
  refine ⟨original.geometry,original.instructions,?_⟩
  change larger.addressing.compatibleWindows
  rw [extension.addressing]
  exact original.addressWindows

/-- Real copy issue/effect and commit/wait events are located in the actual
full enlarged graph by common prefix monotonicity, not an event callback. -/
theorem observed_copy_issue_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (thread : ThreadCoord (geometry p))
    (index : Nat) (state : MachineState) (before : index≤e.execution.steps thread)
    (reached : runNative p profile thread larger (e.execution.oracle thread) index=state)
    (instruction : Nat) (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte)
    (members : ∀ event∈cpAsyncEvents ((geometry p).threadId thread) instruction read write,event∈state.events) :
    ∃ issue effect,
      (w.graph e).asyncIssue? issue=some (⟨(geometry p).threadId thread,instruction,0,0⟩,
        ⟨⟨(geometry p).threadId thread,instruction,0⟩,.group .copy⟩) ∧
      (w.graph e).programPoint issue=some ⟨(geometry p).threadId thread,instruction,0,0⟩ ∧
      (w.graph e).event? effect=some ⟨.asynchronous ((geometry p).threadId thread) instruction 0 1,
        .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩⟩ ∧
      (w.graph e).memory? effect=some
        ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩ ∧
      (w.graph e).asyncEffectOf issue effect := by
  have issueMember:=members _ (List.mem_of_getElem? (cpAsyncEvents_issue ((geometry p).threadId thread) instruction read write))
  have writeMember:=members _ (List.mem_of_getElem? (cpAsyncEvents_write ((geometry p).threadId thread) instruction read write))
  obtain ⟨issue,issueHere⟩:=observed_event_of_prefix e admitted thread index before state reached _ issueMember
  obtain ⟨effect,effectHere⟩:=observed_event_of_prefix e admitted thread index before state reached _ writeMember
  have actualIssue : (w.graph e).event? issue=some
      ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,
        .asyncIssue ⟨⟨(geometry p).threadId thread,instruction,0⟩,.group .copy⟩⟩:=
    issueHere w.rf w.co w.sc
  have actualWrite : (w.graph e).event? effect=some
      ⟨.asynchronous ((geometry p).threadId thread) instruction 0 1,
        .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩⟩:=
    effectHere w.rf w.co w.sc
  have issueRecord : (w.graph e).asyncIssue? issue=some
      (⟨(geometry p).threadId thread,instruction,0,0⟩,
        ⟨⟨(geometry p).threadId thread,instruction,0⟩,.group .copy⟩):=by
    simp [ExecutionGraph.asyncIssue?,actualIssue]
  have program : (w.graph e).programPoint issue=some ⟨(geometry p).threadId thread,instruction,0,0⟩:=by
    simp [ExecutionGraph.programPoint,actualIssue,Event.programPoint,EventOrigin.programPoint]
  have memory : (w.graph e).memory? effect=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩:=by
    simp [ExecutionGraph.memory?,actualWrite,Event.memory?]
  exact ⟨issue,effect,issueRecord,program,actualWrite,memory,_,_,_,issueRecord,actualWrite,rfl⟩

theorem observed_copy_commit_wait (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (thread : ThreadCoord (geometry p))
    (index : Nat) (s : MachineState) (before : index≤e.execution.steps thread)
    (reached : runNative p profile thread larger (e.execution.oracle thread) index=copyPublished p thread s) :
    ∃ commit wait,
      (w.graph e).isCommit commit .copy ∧
      (w.graph e).programPoint commit=some ⟨(geometry p).threadId thread,s.instruction,0,0⟩ ∧
      (w.graph e).asyncWait? wait=some
        (⟨(geometry p).threadId thread,s.instruction+1,0,0⟩,⟨.copy,0,.full⟩) ∧
      (w.graph e).programPoint wait=some ⟨(geometry p).threadId thread,s.instruction+1,0,0⟩ := by
  have commitMember : (⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.asyncCommit .copy⟩ : Event SymbolicByte)∈
      (copyPublished p thread s).events:=by
    rw [publication_actual_events]
    exact List.mem_append_right _ (by simp)
  have waitMember : (⟨.program ⟨(geometry p).threadId thread,s.instruction+1,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩ : Event SymbolicByte)∈
      (copyPublished p thread s).events:=by
    rw [publication_actual_events]
    exact List.mem_append_right _ (by simp)
  obtain ⟨commit,commitHere⟩:=observed_event_of_prefix e admitted thread index before _ reached _ commitMember
  obtain ⟨wait,waitHere⟩:=observed_event_of_prefix e admitted thread index before _ reached _ waitMember
  have actualCommit : (w.graph e).event? commit=some
      ⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.asyncCommit .copy⟩:=
    commitHere w.rf w.co w.sc
  have actualWait : (w.graph e).event? wait=some
      ⟨.program ⟨(geometry p).threadId thread,s.instruction+1,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩:=
    waitHere w.rf w.co w.sc
  refine ⟨commit,wait,⟨_,_,actualCommit,rfl,rfl⟩,?_,?_,?_⟩
  · simp [ExecutionGraph.programPoint,actualCommit,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.asyncWait?,actualWait]
  · simp [ExecutionGraph.programPoint,actualWait,Event.programPoint,EventOrigin.programPoint]

#print axioms extended_kernel_admitted
#print axioms observed_copy_issue_write
#print axioms observed_copy_commit_wait
end AmpereTiledMatmul.NativeFrame
