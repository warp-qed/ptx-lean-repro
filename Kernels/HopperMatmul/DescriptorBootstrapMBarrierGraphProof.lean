import Kernels.HopperMatmul.DescriptorBootstrapMBarrierTraceProof
import Common.PTX.MBarrierProjectionIdentityRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem diagnosticMBarrierInventory_nodup :
    ((geometry params).threadCoords.flatMap diagnosticThreadMBarrierEvents).Nodup:=by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro thread member
    exact List.Nodup.of_map Event.origin (diagnosticThreadMBarrierEvents_origins_nodup thread)
  · apply (geometry params).threadCoords_nodup.imp
    intro first last different
    apply List.disjoint_left.mpr
    intro event firstMember lastMember
    have firstOwner:=diagnosticThreadMBarrierEvents_owned first event firstMember
    have lastOwner:=diagnosticThreadMBarrierEvents_owned last event lastMember
    have sameId:=Participant.gpuThread.inj (firstOwner.symm.trans lastOwner)
    exact different ((geometry params).threadId_injective sameId)

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem investigation_raw_mbarrier_events :
    mbarrierEvents e.execution.events=(geometry params).threadCoords.flatMap diagnosticThreadMBarrierEvents:=by
  have each : (fun thread : ThreadCoord (geometry params)=>mbarrierEvents (e.execution.finalState thread).events)=diagnosticThreadMBarrierEvents:=by
    funext thread
    exact investigation_thread_mbarrier_events profile initial a b pre answers two tail e same thread
  simp only [mbarrierEvents,ExecutionCandidate.events,ExecutionCandidate.threadEvents,List.filterMap_flatMap]
  exact congrArg ((geometry params).threadCoords.flatMap) each

/-- Entire observed-graph coverage and no duplicate mbarrier event. This
prevents a history construction from silently selecting one copy while
leaving a duplicate or an unlisted completion outside the history. -/
theorem investigation_observed_mbarrier_events :
    mbarrierEvents e.events=(geometry params).threadCoords.flatMap diagnosticThreadMBarrierEvents:=by
  have observerEmpty : mbarrierEvents e.observerEvents=[]:=by
    apply mbarrierEvents_empty_of_memory
    intro event member
    obtain ⟨site,here,rfl⟩:=List.mem_map.mp member
    exact ⟨_,rfl⟩
  have startEmpty : mbarrierEvents
      [({origin:=.boundary (kernel params profile initial).geometry.launch,kind:=.boundary .kernelStart}:Event SymbolicByte)]=[]:=rfl
  have endEmpty : mbarrierEvents
      [({origin:=.boundary (kernel params profile initial).geometry.launch,kind:=.boundary .kernelEnd}:Event SymbolicByte)]=[]:=rfl
  simp only [ObservedExecution.events,mbarrierEvents_append,startEmpty,endEmpty,observerEmpty,List.nil_append,List.append_nil]
  exact investigation_raw_mbarrier_events profile initial a b pre answers two tail e same

theorem investigation_mbarrier_event_id_unique (w : ConsistencyWitness)
    (first last : Nat) (event : Event SymbolicByte) (record : MBarrierRecord)
    (left : (w.graph e).event? first=some event) (right : (w.graph e).event? last=some event)
    (kind : event.kind=.mbarrier record) : first=last:=by
  have nodup : (mbarrierEvents (w.graph e).events).Nodup:=by
    change (mbarrierEvents e.events).Nodup
    rw [investigation_observed_mbarrier_events profile initial a b pre answers two tail e same]
    exact diagnosticMBarrierInventory_nodup
  exact (w.graph e).mbarrier_event_unique_of_projection_nodup nodup first last event record left right kind
end Actual
#print axioms diagnosticMBarrierInventory_nodup
#print axioms investigation_raw_mbarrier_events
#print axioms investigation_observed_mbarrier_events
#print axioms investigation_mbarrier_event_id_unique
end HopperMatmul.DescriptorBootstrap
