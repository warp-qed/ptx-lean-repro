import Kernels.HopperMatmulParam.WgmmaDotUpdateProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def successfulAcquireRecord (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32) :
    MBarrierRecord :=
  ⟨objectAddress p thread (stageIndex counter),.acquire,.cta,
    .wait ⟨.primary,.parity (phaseWord counter),true,none⟩⟩

def successfulAcquireEvent (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (instruction : Nat) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,
    .mbarrier (successfulAcquireRecord p thread counter)⟩

theorem WaitTrace.successful_acquire {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    ∃ before : MachineState,O before.query=.scalar (.predicate true) ∧ final.instruction=before.instruction+2 ∧
      successfulAcquireEvent p thread counter before.instruction∈final.events := by
  induction trace with
  | success state answer=>
    refine ⟨state,answer,rfl,?_⟩
    simp [successfulAcquireEvent,successfulAcquireRecord,pollResult,waitResult,MachineState.advance]
  | retry state count final answer tail ih=>exact ih

/-- The successful acquiring parity wait is an actual event before this
exact issue, retaining its real barrier address and parity. No phase matching
or transfer completion is asserted without the lifecycle proof. -/
theorem compute_successful_acquire_wait_before_issue
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc=24) (running : entry.status=.running) (operation : Nat)
    (operationHere : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
        ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩)) :
    ∃ waitId instruction,
      (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter instruction) ∧
      (w.graph e).mbarrier? waitId=some (successfulAcquireRecord p thread counter) ∧
      instruction+7=(descriptorPrefix counter snapshot.waited 5).instruction ∧
      (w.graph e).po waitId operation := by
  obtain ⟨before,answer,clock,member⟩:=snapshot.trace.successful_acquire
  have stageFrame:=stage_frame counter entry 8 (by decide)
  have waitControl:=snapshot.trace.control (by rw [stageFrame.1,pc])
  have waitedRunning : snapshot.waited.status=.running :=
    waitControl.2.trans (stageFrame.2.1.trans running)
  have beforeExit:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p initial)
    (e.execution.oracle thread) (e.execution.steps thread) (start+8+snapshot.polls) (complete thread) (by
      change (runState p profile initial thread (e.execution.oracle thread) (start+8+snapshot.polls)).status=.running
      rw [run.waitedRun];exact waitedRunning)
  obtain ⟨waitId,observed⟩:=observed_event_of_prefix e admitted thread (start+8+snapshot.polls)
    (by omega) snapshot.waited run.waitedRun
    (successfulAcquireEvent p thread counter before.instruction) member
  have graphHere : (w.graph e).event? waitId=some
      (successfulAcquireEvent p thread counter before.instruction) := observed w.rf w.co w.sc
  have inputClock:=(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.1
  have difference : before.instruction+7=(descriptorPrefix counter snapshot.waited 5).instruction := by omega
  have waitPoint:=(w.graph e).program_point_of_event waitId
    (successfulAcquireEvent p thread counter before.instruction)
    ⟨(geometry p).threadId thread,before.instruction,0,0⟩ graphHere rfl
  have issueEvent:=(w.graph e).event_of_wgmma_issue operation
    ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
    multiplySpec.n (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) operationHere
  have issuePoint:=(w.graph e).program_point_of_event operation _
    ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩ issueEvent rfl
  refine ⟨waitId,before.instruction,graphHere,?_,difference,?_⟩
  · simp [ExecutionGraph.mbarrier?,graphHere,successfulAcquireEvent]
  · exact (w.graph e).po_of_instruction_lt waitId operation _ _ waitPoint issuePoint rfl (by
      change before.instruction<(descriptorPrefix counter snapshot.waited 5).instruction
      omega)

#print axioms WaitTrace.successful_acquire
#print axioms compute_successful_acquire_wait_before_issue
end HopperMatmulParam
