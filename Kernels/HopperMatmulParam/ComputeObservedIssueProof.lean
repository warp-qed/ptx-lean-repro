import Kernels.HopperMatmulParam.ComputeCompletionEventsProof
import Kernels.HopperMatmulParam.WgmmaRecordOperandsProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem compute_actual_issue_graph
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc=24) (running : entry.status=.running) :
    ∃ operation,(w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
        ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩) := by
  let event:=snapshot.data.operation (descriptorPrefix counter snapshot.waited 5) (geometry p) thread
  have issuedMember : event∈snapshot.issued.events := by
    rw [snapshot.valid.nextState,snapshot.data.emitted_events]
    simp [event]
  have member : event∈snapshot.final.events := by
    change event∈(computedState p thread snapshot.issued).events
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance,issuedMember]
  have finishedRunning : snapshot.final.status=.running := (snapshot.control pc).2.trans running
  have before:=MachineState.running_index_before_exit (kernel p profile initial).program
    (kernel p profile initial).geometry thread (kernel p profile initial).profile (kernel p profile initial).memory
    (e.execution.oracle thread) (e.execution.steps thread) (start+snapshot.steps) (complete thread) (by
      change (runState p profile initial thread (e.execution.oracle thread) (start+snapshot.steps)).status=.running
      rw [run.finalRun];exact finishedRunning)
  obtain ⟨operation,observed⟩:=observed_event_of_prefix e admitted thread (start+snapshot.steps)
    (by omega) snapshot.final run.finalRun event member
  have here : (w.graph e).event? operation=some event:=observed w.rf w.co w.sc
  refine ⟨operation,?_⟩
  simp only [ExecutionGraph.wgmmaIssue?,here,event,MachineState.WgmmaData.operation]

#print axioms compute_actual_issue_graph
end HopperMatmulParam
