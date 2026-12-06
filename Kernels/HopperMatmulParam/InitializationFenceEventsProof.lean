import Kernels.HopperMatmulParam.SourceRegionProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def initializationFencePoint (p : Params) (thread : ThreadCoord (geometry p))
    (prefill : MachineState) : ProgramPoint :=
  ⟨(geometry p).threadId thread,(loopInitPrefix prefill 5).instruction,0,0⟩

def initializationFenceEvent (p : Params) (thread : ThreadCoord (geometry p))
    (prefill : MachineState) : Event SymbolicByte :=
  ⟨.program (initializationFencePoint p thread prefill),
    .wgmmaControl ⟨(loopInitPrefix prefill 5).pc,.fence⟩⟩

theorem initialization_fence_mem (p : Params) (thread : ThreadCoord (geometry p))
    (prefill : MachineState) :
    initializationFenceEvent p thread prefill∈(loopReady p thread prefill).events := by
  simp [initializationFenceEvent,initializationFencePoint,loopReady,
    MachineState.advance,MachineState.emitKinds]

theorem entry_fence_instruction (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ExecutionCandidate (kernel p profile initial)) (admitted : KernelAdmitted (kernel p profile initial))
    (thread : ThreadCoord (geometry p)) (entry : EntrySnapshot p initial profile thread (e.oracle thread)) :
    (initializationFencePoint p thread entry.prefill).instruction=prefillSteps p thread+6 := by
  have readyClock:=MachineState.run_instruction_of_running program (geometry p) thread profile
    (memory p initial) (e.oracle thread) admitted.instructions (prefillSteps p thread+6) (by
      change (runState p profile initial thread (e.oracle thread) (prefillSteps p thread+6)).status=.running
      rw [entry.readyRun];exact entry.readyRunning)
  change (runState p profile initial thread (e.oracle thread) (prefillSteps p thread+6)).instruction=_ at readyClock
  rw [entry.readyRun] at readyClock
  change (loopInitPrefix entry.prefill 5).instruction+1=_ at readyClock
  change (loopInitPrefix entry.prefill 5).instruction=_
  omega

theorem entry_fence_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (entry : EntrySnapshot p initial profile thread (e.execution.oracle thread)) :
    ∃ fence,(w.graph e).wgmmaControl? fence=some
      (initializationFencePoint p thread entry.prefill,
        ⟨(loopInitPrefix entry.prefill 5).pc,.fence⟩) := by
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p initial)
    (e.execution.oracle thread) (e.execution.steps thread) (prefillSteps p thread+6) (complete thread) (by
      change (runState p profile initial thread (e.execution.oracle thread) (prefillSteps p thread+6)).status=.running
      rw [entry.readyRun];exact entry.readyRunning)
  obtain ⟨fence,found⟩:=observed_event_of_prefix e admitted thread (prefillSteps p thread+6)
    (by omega) entry.ready entry.readyRun (initializationFenceEvent p thread entry.prefill)
    (initialization_fence_mem p thread entry.prefill)
  refine ⟨fence,?_⟩
  have graphHere : (w.graph e).event? fence=some (initializationFenceEvent p thread entry.prefill) := found w.rf w.co w.sc
  simp [ExecutionGraph.wgmmaControl?,graphHere,initializationFenceEvent]

#print axioms initialization_fence_mem
#print axioms entry_fence_instruction
#print axioms entry_fence_observed
end HopperMatmulParam
