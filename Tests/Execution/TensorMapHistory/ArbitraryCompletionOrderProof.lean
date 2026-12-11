import Tests.Execution.TensorMapHistory.ArbitraryControlIntervalProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem ActualControlAnchors.completion_arrival_distinct (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (map : TensorMap2D) (rounds : Nat)
    (anchors : ActualControlAnchors graph matching map rounds) :
    anchors.completion.index≠anchors.arrival.index := by
  intro equal
  have events:=ActualControlAnchor.event_eq_of_index_eq _ _ _ _ anchors.completion anchors.arrival equal
  have origins:=congrArg Event.origin events
  cases origins

theorem actual_completion_index_positive (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds) :
    0<anchors.completion.index := by
  have zero:=actual_control_initial_index_zero profile trace complete witness constraints map rounds projected anchors
  by_contra absent
  have events:=ActualControlAnchor.event_eq_of_index_eq _ _ _ _ anchors.completion anchors.initialized (by omega)
  have origins:=congrArg Event.origin events
  cases origins

/-- A successful actual wait cannot precede its sole transaction completion.
If completion were still absent,only initialization,one positive arrival and
state-preserving waits could precede it,leaving primary phase0. -/
theorem actual_completion_before_wait (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds) :
    anchors.completion.index<anchors.waited.index := by
  have chain:=anchors.program_index_chain _ _ map rounds constraints.mbarriers
  have zero:=actual_control_initial_index_zero profile trace complete witness constraints map rounds projected anchors
  have initialized:=actual_control_initialized_life profile trace complete witness constraints map rounds projected anchors
  have aBound:=(List.getElem?_eq_some_iff.mp anchors.arrival.position).1
  have wBound:=(List.getElem?_eq_some_iff.mp anchors.waited.position).1
  by_contra late
  have notCompleted : anchors.waited.index≤anchors.completion.index:=by omega
  have firstGap:=actual_control_wait_gap profile trace complete witness constraints map rounds projected anchors
    1 anchors.arrival.index (by omega) (by omega)
    (by intro index lower upper;exact ⟨by omega,by omega,by omega,by omega⟩)
  have initialActive : (witness.mbarriers.state ⟨6,128⟩ anchors.arrival.index).active=some oneArrivalCounts := by
    rw [firstGap,initialized]
  obtain ⟨first,updated,active⟩:=ActualControlAnchor.update_counts _ _ _ anchors.arrival constraints.mbarriers
    ⟨barrierAddress,.release,.cta,.update (.arrive 1 false 16 false) none⟩ rfl
    (.arrive 1 false 16 false) none rfl oneArrivalCounts initialActive
  have primaryZero:=MBarrierCounts.arrive_positive_primary_frame oneArrivalCounts first 16 rfl (by decide) updated
  change first.primary=0 at primaryZero
  have lastGap:=actual_control_wait_gap profile trace complete witness constraints map rounds projected anchors
    (anchors.arrival.index+1) anchors.waited.index (by omega) (by omega)
    (by intro index lower upper;exact ⟨by omega,by omega,by omega,by omega⟩)
  obtain ⟨atWait,waitActive,phase⟩:=anchors.successful_wait_counts _ _ map rounds constraints.mbarriers
  rw [lastGap] at waitActive
  have same:=Option.some.inj (waitActive.symm.trans active)
  subst atWait
  omega

#print axioms ActualControlAnchors.completion_arrival_distinct
#print axioms actual_completion_index_positive
#print axioms actual_completion_before_wait
end PTX.Model.Tests.TensorMapHistory
