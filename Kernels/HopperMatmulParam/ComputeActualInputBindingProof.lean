import Kernels.HopperMatmulParam.ComputeObservedIssueProof
import Common.Proof.Execution.Collectives.WgmmaActualOperandRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem compute_issued_event_in_graph
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc = 24) (running : entry.status = .running)
    (event : Event SymbolicByte) (member : event ∈ snapshot.issued.events) :
    ∃ id, (w.graph e).event? id = some event := by
  have retained : event ∈ snapshot.final.events := by
    change event ∈ (computedState p thread snapshot.issued).events
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance,member]
  have finalRunning : snapshot.final.status = .running := (snapshot.control pc).2.trans running
  have before := MachineState.running_index_before_exit (kernel p profile initial).program
    (kernel p profile initial).geometry thread (kernel p profile initial).profile (kernel p profile initial).memory
    (e.execution.oracle thread) (e.execution.steps thread) (start+snapshot.steps) (complete thread) (by
      change (runState p profile initial thread (e.execution.oracle thread) (start+snapshot.steps)).status = .running
      rw [run.finalRun]
      exact finalRunning)
  obtain ⟨id,here⟩ := observed_event_of_prefix e admitted thread (start+snapshot.steps) (by omega)
    snapshot.final run.finalRun event retained
  exact ⟨id,here w.rf w.co w.sc⟩

theorem compute_actual_shared_a_binding
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc = 24) (running : entry.status = .running)
    (descriptor : WgmmaDescriptor) (transpose : Bool)
    (storage : (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).aStorage = .shared descriptor transpose)
    (element : Fin 8)
    (resolved : (memory p initial).addressing.resolve ((geometry p).threadId thread) .sharedCTA
      (wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose)
        (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) element).row.val
        (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) element).column.val) =
      some ⟨.shared ((geometry p).threadId thread).cta,
        wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose)
          (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) element).row.val
          (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) element).column.val⟩) :
    ∃ read, (w.graph e).wgmmaInputRead
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      element.val
      (wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose)
        (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) element).row.val
        (wgmma64A (wgmmaThreadLane ((geometry p).threadId thread)) element).column.val)
      multiplySpec.format ((snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).a element) read := by
  obtain ⟨access,actual,member⟩ := snapshot.data.shared_a_actual
    (descriptorPrefix counter snapshot.waited 5) snapshot.issued (geometry p) thread
    (memory p initial) (e.execution.oracle thread) snapshot.valid descriptor transpose storage element
  obtain ⟨space,base,size,payload⟩ := MachineState.wgmmaSharedRead_fixed_address_sound
    (memory p initial) ((geometry p).threadId thread) (e.execution.oracle thread) _
    multiplySpec.format descriptor transpose _ _ access _ actual resolved
  obtain ⟨read,here⟩ := compute_issued_event_in_graph p profile initial e w admitted complete
    thread start counter entry snapshot run pc running _ member
  exact ⟨read,(w.graph e).wgmmaInputRead_of_event read
    ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
    element.val _ _ _ access here space base size payload⟩

#print axioms compute_issued_event_in_graph
#print axioms compute_actual_shared_a_binding

theorem compute_actual_shared_b_binding
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc = 24) (running : entry.status = .running)
    (piece : Fin (multiplySpec.n.val+1))
    (resolved : (memory p initial).addressing.resolve ((geometry p).threadId thread) .sharedCTA
      (wgmmaOperandByteAddress (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).bDescriptor
        .b16 (wgmmaMajorFromTranspose multiplySpec.transposeB)
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).column.val
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).row.val) =
      some ⟨.shared ((geometry p).threadId thread).cta,
        wgmmaOperandByteAddress (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).bDescriptor
          .b16 (wgmmaMajorFromTranspose multiplySpec.transposeB)
          (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).column.val
          (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).row.val⟩) :
    ∃ read, (w.graph e).wgmmaInputRead
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      (8+piece.val)
      (wgmmaOperandByteAddress (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).bDescriptor
        .b16 (wgmmaMajorFromTranspose multiplySpec.transposeB)
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).column.val
        (wgmma64B multiplySpec.n (wgmmaThreadLane ((geometry p).threadId thread)) piece).row.val)
      multiplySpec.format ((snapshot.data.record (descriptorPrefix counter snapshot.waited 5)).b piece) read := by
  obtain ⟨actual,member⟩ := snapshot.data.shared_b_actual
    (descriptorPrefix counter snapshot.waited 5) snapshot.issued (geometry p) thread
    (memory p initial) (e.execution.oracle thread) snapshot.valid piece
  obtain ⟨space,base,size,payload⟩ := MachineState.wgmmaSharedRead_fixed_address_sound
    (memory p initial) ((geometry p).threadId thread) (e.execution.oracle thread) _
    multiplySpec.format _ multiplySpec.transposeB _ _ (snapshot.data.b piece).1 _ actual resolved
  obtain ⟨read,here⟩ := compute_issued_event_in_graph p profile initial e w admitted complete
    thread start counter entry snapshot run pc running _ member
  exact ⟨read,(w.graph e).wgmmaInputRead_of_event read
    ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
    (8+piece.val) _ _ _ (snapshot.data.b piece).1 here space base size payload⟩

theorem compute_actual_wgmma_async_issue
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc = 24) (running : entry.status = .running) :
    ∃ issue, (w.graph e).asyncIssue? issue = some
      (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,1,0⟩,
        ⟨⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0⟩,.group .wgmma⟩) := by
  have member := snapshot.data.actual_async_issue_mem
    (descriptorPrefix counter snapshot.waited 5) snapshot.issued (geometry p) thread
    (memory p initial) (e.execution.oracle thread) snapshot.valid
  obtain ⟨issue,here⟩ := compute_issued_event_in_graph p profile initial e w admitted complete
    thread start counter entry snapshot run pc running _ member
  exact ⟨issue,by simp [ExecutionGraph.asyncIssue?,here,MachineState.WgmmaData.issue]⟩

#print axioms compute_actual_shared_b_binding
#print axioms compute_actual_wgmma_async_issue

end HopperMatmulParam
