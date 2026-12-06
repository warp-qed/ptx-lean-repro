import Kernels.HopperMatmulParam.SourceControlLogProof
import Kernels.HopperMatmulParam.ComputeSuccessfulAcquireProof
import Kernels.HopperMatmulParam.SourceArrivalLookupProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A real source iteration's successful acquiring wait occurs ten dynamic
instructions before its CTA invocation, with all failed polls retained. -/
theorem SourceControlIteration.successful_wait_graph
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (producer : Bool)
    (iteration : SourceIteration)
    (actual : SourceControlIteration p initial profile thread (e.execution.oracle thread) tripCount producer iteration) :
    ∃ waitId instruction,
      (w.graph e).event? waitId=some (successfulAcquireEvent p thread iteration.1 instruction) ∧
      (w.graph e).mbarrier? waitId=some (successfulAcquireRecord p thread iteration.1) ∧
      instruction+10=iteration.2 := by
  obtain ⟨index,entry,snapshot,pc,running,clock⟩:=actual
  obtain ⟨before,answer,waitClock,member⟩:=snapshot.computed.trace.successful_acquire
  have stageFrame:=stage_frame iteration.1 entry 8 (by decide)
  have waitControl:=snapshot.computed.trace.control (by rw [stageFrame.1,pc])
  have waitedRunning : snapshot.computed.waited.status=.running :=
    waitControl.2.trans (stageFrame.2.1.trans running)
  have beforeExit:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p initial)
    (e.execution.oracle thread) (e.execution.steps thread) (index+8+snapshot.computed.polls) (complete thread) (by
      change (runState p profile initial thread (e.execution.oracle thread) _).status=.running
      rw [snapshot.computeRun.waitedRun];exact waitedRunning)
  obtain ⟨waitId,observed⟩:=observed_event_of_prefix e admitted thread (index+8+snapshot.computed.polls)
    (by omega) snapshot.computed.waited snapshot.computeRun.waitedRun
    (successfulAcquireEvent p thread iteration.1 before.instruction) member
  have graphHere : (w.graph e).event? waitId=some
      (successfulAcquireEvent p thread iteration.1 before.instruction):=observed w.rf w.co w.sc
  have descriptorClock:=(descriptor_frame iteration.1 snapshot.computed.waited 5 (by decide)).2.2.2.1
  have ctaClock:=snapshot.wgmma_cta_clock
  refine ⟨waitId,before.instruction,graphHere,?_,?_⟩
  · simp [ExecutionGraph.mbarrier?,graphHere,successfulAcquireEvent]
  · omega

theorem source_arrival_member_has_graph_event
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) (record : MBarrierRecord)
    (member : (point,record)∈sourceArrivals (e.execution.finalState thread).events) :
    ∃ id,(w.graph e).event? id=some ⟨.program point,.mbarrier record⟩ := by
  obtain ⟨event,inThread,projected⟩:=List.mem_filterMap.mp member
  have eventEq:=(source_arrival_some_data event point record projected).1
  have raw : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,inThread⟩
  have observed : event∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
  refine ⟨id,?_⟩
  change e.events[id]?=_
  rw [here,eventEq]

#print axioms SourceControlIteration.successful_wait_graph
#print axioms source_arrival_member_has_graph_event
end HopperMatmulParam
