import Tests.Execution.TensorMapHistory.ArbitraryDescriptorReadProof
import Common.Proof.Execution.Collectives.MBarrierProjectionIdentityRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Source-list projection only,not the atomic object's serialization.
The unknown descriptor determines the actual complete-tx byte count. -/
def consumerControlSourceEvents (map : TensorMap2D) (rounds : Nat) : List (Event SymbolicByte) :=
  [controlEvent 3 .relaxed (.initialize .v0 1),
   controlEvent 5 .release (.update (.arrive 1 false 16 false) none),
   consumerUnknownCompletion map]++
  (List.range rounds).map (fun n=>controlEvent (7+2*n) .acquire (.wait ⟨.primary,.parity 0,false,none⟩))++
  [controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩),
   controlEvent (11+2*rounds) .relaxed .invalidate]

private theorem observed_control_projection {kernel : KernelLaunch} (observed : ObservedExecution kernel) :
    mbarrierEvents observed.events=mbarrierEvents observed.execution.events := by
  simp [ObservedExecution.events,mbarrierEvents,ObservedExecution.observerEvents,
    List.filterMap_map,List.filterMap_cons,List.filterMap_nil,List.filterMap_append,Function.comp_def,Event.mbarrierOnly?,observerEvent]

/-- Every control record of a successful unknown-map consumer is retained,
including all failed polls and invalidation;data effects add no object updates. -/
theorem consumer_source_control_projection (map : TensorMap2D)
    (effects : List (Event SymbolicByte)) (rounds : Nat)
    (access0 access1 : MemoryAccess SymbolicByte)
    (onlyMemory : ∀ event∈effects,∃ operation,event.kind=.memory operation) :
    mbarrierEvents (consumerSourceEvents map effects rounds access0 access1)=consumerControlSourceEvents map rounds := by
  have empty:=mbarrierEvents_empty_of_memory effects onlyMemory
  simp only [consumerSourceEvents,tma2DEvents,mbarrierEvents_append,empty]
  simp [mbarrierEvents,Event.mbarrierOnly?,consumerControlSourceEvents,consumerUnknownCompletion,
    consumerDescriptorEvent,consumerSourceReadEvent,consumerArrived,consumerAsyncFence,
    consumerInitialized,consumerAcquired,consumerParameter,consumerStart,parameterResult,
    MachineState.initial,MachineState.advance,MachineState.write,MachineState.emitMemory,
    controlEvent,List.filterMap_map,List.filterMap_cons,List.filterMap_nil,List.filterMap_append,Function.comp_def,List.append_assoc]

/-- The ENTIRE common history has these actual controls for some valid map
and arbitrary finite polling. No chosen Oracle,Consistent,noMixed or object
matching order is supplied. The projected list order is not a protocol premise. -/
theorem complete_trace_control_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) :
    ∃ map rounds,map.valid ∧
      mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds := by
  cases trace with
  | cons producer tail=>
    cases tail with
    | cons consumer remaining=>
      cases remaining
      obtain ⟨old,_,_,producerEvents⟩:=completed_producer_candidate_source profile _ producer.execution complete.1
      have producerNormal : producer.execution.events=(producerReleased old).events++
          [⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩] := producerEvents.trans (producer_unknown_candidate_events profile _ old)
      obtain ⟨map,effects,query,rounds,access0,access1,_,valid,_,onlyMemory,_,_,consumerEvents,_⟩:=
        completed_consumer_candidate_source profile _ consumer.execution complete.2.1
      have consumerNormal : consumer.execution.events=consumerSourceEvents map effects rounds access0 access1:=consumerEvents
      refine ⟨map,rounds,valid,?_⟩
      change mbarrierEvents (SequentialTrace.cons producer (SequentialTrace.cons consumer (SequentialTrace.nil final))).events=_
      rw [SequentialTrace.events_cons,SequentialTrace.events_cons,SequentialTrace.events_nil,List.append_nil,
        mbarrierEvents_append,observed_control_projection,observed_control_projection,
        producerNormal,consumerNormal,consumer_source_control_projection map effects rounds access0 access1 onlyMemory]
      have producerEmpty : mbarrierEvents ((producerReleased old).events++[⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩])=[] := by
        simp [mbarrierEvents,Event.mbarrierOnly?,producerReleased,producerUpdated,producerParameters,
          producerFirst,producerStart,parameterResult,MachineState.initial,MachineState.advance,
          MachineState.write,MachineState.emitMemory,MachineState.TensorMapReplaceData.events,List.filterMap_cons,List.filterMap_nil,List.filterMap_append]
      rw [producerEmpty,List.nil_append]

theorem consumer_control_source_length (map : TensorMap2D) (rounds : Nat) :
    (consumerControlSourceEvents map rounds).length=rounds+5 := by
  simp [consumerControlSourceEvents]

#print axioms consumer_source_control_projection
#print axioms complete_trace_control_source
#print axioms consumer_control_source_length
end PTX.Model.Tests.TensorMapHistory
