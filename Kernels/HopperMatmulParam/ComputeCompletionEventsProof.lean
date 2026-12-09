import Kernels.HopperMatmulParam.ComputeRegisterWaitProof
import Common.Proof.Observation.ObservedPrefixEventRules
import Common.Proof.Witness.AsyncGroupRankRules
namespace HopperMatmulParam
open PTX.Model

def computeCommitEvent (p : Params) (thread : ThreadCoord (geometry p)) (issued : MachineState) :
    Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,issued.instruction,1,1⟩,.asyncCommit .wgmma⟩

def computeWaitEvent (p : Params) (thread : ThreadCoord (geometry p)) (issued : MachineState) :
    Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,issued.instruction+1,1,1⟩,.asyncWait ⟨.wgmma,0,.full⟩⟩

theorem compute_commit_event_mem (p : Params) (thread : ThreadCoord (geometry p)) (issued : MachineState) :
    computeCommitEvent p thread issued∈(computedState p thread issued).events := by
  simp [computeCommitEvent,computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
    MachineState.emitKinds,MachineState.advance]

theorem compute_wait_event_mem (p : Params) (thread : ThreadCoord (geometry p)) (issued : MachineState) :
    computeWaitEvent p thread issued∈(computedState p thread issued).events := by
  simp [computeWaitEvent,computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
    MachineState.emitKinds,MachineState.advance]

/-- Both completion-control events occur in the same observed execution
graph and the same fixed witness as the corresponding WGMMA issue. -/
theorem compute_completion_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc=24) (running : entry.status=.running) :
    ∃ commit wait,
      (w.graph e).event? commit=some (computeCommitEvent p thread snapshot.issued) ∧
      (w.graph e).event? wait=some (computeWaitEvent p thread snapshot.issued) := by
  have finishedRunning : snapshot.final.status=.running := (snapshot.control pc).2.trans running
  have before:=MachineState.running_index_before_exit (kernel p profile initial).program
    (kernel p profile initial).geometry thread (kernel p profile initial).profile (kernel p profile initial).memory
    (e.execution.oracle thread) (e.execution.steps thread) (start+snapshot.steps) (complete thread) (by
      change (runState p profile initial thread (e.execution.oracle thread) (start+snapshot.steps)).status=.running
      rw [run.finalRun];exact finishedRunning)
  obtain ⟨commit,commitHere⟩:=observed_event_of_prefix e admitted thread (start+snapshot.steps)
    (by omega) snapshot.final run.finalRun (computeCommitEvent p thread snapshot.issued)
    (compute_commit_event_mem p thread snapshot.issued)
  obtain ⟨wait,waitHere⟩:=observed_event_of_prefix e admitted thread (start+snapshot.steps)
    (by omega) snapshot.final run.finalRun (computeWaitEvent p thread snapshot.issued)
    (compute_wait_event_mem p thread snapshot.issued)
  exact ⟨commit,wait,commitHere w.rf w.co w.sc,waitHere w.rf w.co w.sc⟩

#print axioms compute_commit_event_mem
#print axioms compute_wait_event_mem
#print axioms compute_completion_events
end HopperMatmulParam
