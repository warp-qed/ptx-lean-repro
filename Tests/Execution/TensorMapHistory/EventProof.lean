import Tests.Execution.TensorMapHistory.MemoryPlanProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def producerEvents : List (Event SymbolicByte) :=
  (producerReleased oldMap).events++[⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩]
def consumerEvents (first second : BitVec 64) : List (Event SymbolicByte) :=
  (consumerInvalidated first second).events++[⟨.program ⟨thread 1,12,0,0⟩,.threadExit⟩]

theorem producer_candidate_events (profile : MachineProfile) (initial : InitialMemory) :
    (producerCandidate profile initial oldMap).events=producerEvents := by
  change (geometry 0).threadCoords.flatMap (fun t : ThreadCoord (geometry 0)=>
    (MachineState.run producerProgram (geometry 0) t profile (memory 0) (producerOracle oldMap) 5).events)=_
  rw [show (geometry 0).threadCoords=[coord 0] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [MachineState.run,producer_run_released]
  rfl

theorem consumer_candidate_events (profile : MachineProfile) (initial : InitialMemory)
    (first second : BitVec 64) :
    (consumerCandidate profile initial first second).events=consumerEvents first second := by
  change (geometry 1).threadCoords.flatMap (fun t : ThreadCoord (geometry 1)=>
    (MachineState.run consumerProgram (geometry 1) t profile (memory 1) (consumerOracle newMap first second) 12).events)=_
  rw [show (geometry 1).threadCoords=[coord 1] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [MachineState.run,consumer_run_invalidated]
  rfl

theorem producer_observed_events (profile : MachineProfile) (first second : BitVec 64) :
    (producerObserved profile first second).events=
      [⟨.boundary (geometry 0).launch,.boundary .kernelStart⟩]++producerEvents++
        [⟨.boundary (geometry 0).launch,.boundary .kernelEnd⟩]++
        (producerObserved profile first second).observerEvents := by
  change [_]++(producerCandidate profile _ oldMap).events++[_]++_=_
  rw [producer_candidate_events]
  rfl

theorem consumer_observed_events (profile : MachineProfile) (first second : BitVec 64) :
    (consumerObserved profile first second).events=
      [⟨.boundary (geometry 1).launch,.boundary .kernelStart⟩]++consumerEvents first second++
        [⟨.boundary (geometry 1).launch,.boundary .kernelEnd⟩]++
        (consumerObserved profile first second).observerEvents := by
  change [_]++(consumerCandidate profile _ first second).events++[_]++_=_
  rw [consumer_candidate_events]
  rfl

theorem history_second_offset (profile : MachineProfile) (first second : BitVec 64) :
    (history profile first second).offset 1=168 := by
  change (producerObserved profile first second).events.length+0=168
  rw [producer_observed_event_count]

theorem history_first_offset (profile : MachineProfile) (first second : BitVec 64) :
    (history profile first second).offset 0=0 := rfl

attribute [local irreducible] history

theorem graph_producer_lookup (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (event : Event SymbolicByte)
    (actual : (producerObserved profile first second).events[id]?=some event) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? id=some event := by
  obtain ⟨bound,value⟩:=List.getElem?_eq_some_iff.mp actual
  let index : Fin (producerObserved profile first second).events.length:=⟨id,bound⟩
  have found:=memoryPlan.graph_event_at_stage (history profile first second) w.rf w.co w.sc 0
    ⟨(producerStage profile).launch (inputImage first second),producerObserved profile first second⟩ (by unfold history;rfl) index
  change (w.graph (.stream (history profile first second) memoryPlan)).event?
    ((history profile first second).offset 0+id)=some ((producerObserved profile first second).events[id]) at found
  rw [history_first_offset,value] at found
  simpa only [Nat.zero_add] using found

theorem graph_consumer_lookup (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (event : Event SymbolicByte)
    (actual : (consumerObserved profile first second).events[id]?=some event) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? (168+id)=some event := by
  obtain ⟨bound,value⟩:=List.getElem?_eq_some_iff.mp actual
  let index : Fin (consumerObserved profile first second).events.length:=⟨id,bound⟩
  have found:=memoryPlan.graph_event_at_stage (history profile first second) w.rf w.co w.sc 1
    ⟨(consumerStage profile).launch (producerObserved profile first second).observe,
      consumerObserved profile first second⟩ (by unfold history;rfl) index
  change (w.graph (.stream (history profile first second) memoryPlan)).event?
    ((history profile first second).offset 1+id)=some ((consumerObserved profile first second).events[id]) at found
  rw [history_second_offset,value] at found
  exact found

#print axioms producer_candidate_events
#print axioms consumer_candidate_events
#print axioms graph_consumer_lookup
end PTX.Model.Tests.TensorMapHistory
