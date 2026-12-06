import Kernels.HopperMatmul.DescriptorBootstrapMBarrierEntryProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticThreadMBarrierEvents (thread : ThreadCoord (geometry params)) : List (Event SymbolicByte):=
  (if producerFlag params thread then diagnosticMBarrierPrefix thread else [])++
    [successfulAcquireEvent params thread 0 (waitClock thread 0),
     successfulAcquireEvent params thread 1 (waitClock thread 1)]

/-- The entire existing thread, through output and ret, has exactly its
producer prefix (if any) and the two actual successful primary waits. -/
theorem ThreadExecutionEvidence.mbarrier_points
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (answers : Witness.LoopAnswers) (tail : Oracle)
    (trace : ThreadExecutionEvidence profile thread (investigationOracle thread answers tail) (exitSteps thread)) :
    mbarrierEvents (runState params profile thread (investigationOracle thread answers tail) (exitSteps thread)).events=
      diagnosticThreadMBarrierEvents thread:=by
  have address:=(output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2
  have inactive : ∀ producer : Bool,
      (refillFlag 0 params.slices && producer)=false ∧
      (refillFlag 1 params.slices && producer)=false:=by decide
  rw [trace.completedRun]
  change mbarrierEvents (exitState params thread trace.output.written).events=_
  rw [exit_mbarrier_projection,trace.output.trace.mbarrier_projection,address,
    iteration_mbarrier_projection_inactive trace.second (inactive _).2 trace.poll_counts.2,
    iteration_mbarrier_projection_inactive trace.first (inactive _).1 trace.poll_counts.1,
    trace.entry_mbarrier_projection profile initial a b pre thread answers tail,
    trace.wait_clocks.1,trace.wait_clocks.2]
  simp [diagnosticThreadMBarrierEvents,waitClock,List.append_assoc,Nat.add_assoc]

theorem diagnosticThreadMBarrierEvents_owned (thread : ThreadCoord (geometry params)) :
    ∀ event∈diagnosticThreadMBarrierEvents thread,event.origin.participant=.gpuThread ((geometry params).threadId thread):=by
  cases flag : producerFlag params thread <;>
    simp [diagnosticThreadMBarrierEvents,diagnosticMBarrierPrefix,initializationEvent,
      diagnosticThreadArrivalEvent,diagnosticThreadCompleteEvent,successfulAcquireEvent,flag,
      EventOrigin.participant]

theorem diagnosticThreadMBarrierEvents_origins_nodup (thread : ThreadCoord (geometry params)) :
    ((diagnosticThreadMBarrierEvents thread).map Event.origin).Nodup:=by
  cases flag : producerFlag params thread <;>
    simp [diagnosticThreadMBarrierEvents,diagnosticMBarrierPrefix,initializationEvent,
      diagnosticThreadArrivalEvent,diagnosticThreadCompleteEvent,successfulAcquireEvent,
      diagnosticCopyClock,elementCount,waitClock,prefillSteps,flag,ProgramPoint.mk.injEq]

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same
theorem investigation_thread_mbarrier_events (thread : ThreadCoord (geometry params)) :
    mbarrierEvents (e.execution.finalState thread).events=diagnosticThreadMBarrierEvents thread:=by
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread) (two thread) (tail thread)
  rw [same]
  exact trace.mbarrier_points profile initial a b pre thread (answers thread) (tail thread)
end Actual

#print axioms ThreadExecutionEvidence.mbarrier_points
#print axioms diagnosticThreadMBarrierEvents_owned
#print axioms diagnosticThreadMBarrierEvents_origins_nodup
#print axioms investigation_thread_mbarrier_events
end HopperMatmul.DescriptorBootstrap
