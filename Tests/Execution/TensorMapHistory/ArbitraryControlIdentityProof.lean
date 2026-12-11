import Tests.Execution.TensorMapHistory.ArbitraryControlSourceProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Source dynamic identities remain distinct for an unbounded finite number
of failed waits. In particular,completion is one actual asynchronous event. -/
theorem consumer_control_source_nodup (map : TensorMap2D) (rounds : Nat) :
    (consumerControlSourceEvents map rounds).Nodup := by
  let polls:=(List.range rounds).map (fun n=>controlEvent (7+2*n) .acquire (.wait ⟨.primary,.parity 0,false,none⟩))
  let tail:=[controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩),
    controlEvent (11+2*rounds) .relaxed .invalidate]
  have pollsUnique : polls.Nodup := by
    apply (List.nodup_range (n:=rounds)).map
    intro a b equal
    have clocks:=congrArg (fun event : Event SymbolicByte=>event.origin.programPoint.map ProgramPoint.instruction) equal
    simp only [controlEvent,EventOrigin.programPoint,Option.map_some] at clocks
    have values:=Option.some.inj clocks
    omega
  have tailUnique : tail.Nodup := by simp [tail,controlEvent]
  have joined : (polls++tail).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨pollsUnique,tailUnique,?_⟩
    intro first firstHere last lastHere equal
    obtain ⟨n,_,rfl⟩:=List.mem_map.mp firstHere
    simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at lastHere
    rcases lastHere with rfl | rfl <;> simp [controlEvent] at equal
  have headUnique : ([controlEvent 3 .relaxed (.initialize .v0 1),
      controlEvent 5 .release (.update (.arrive 1 false 16 false) none),consumerUnknownCompletion map] : List (Event SymbolicByte)).Nodup := by
    simp [controlEvent,consumerUnknownCompletion]
  change ([controlEvent 3 .relaxed (.initialize .v0 1),
    controlEvent 5 .release (.update (.arrive 1 false 16 false) none),consumerUnknownCompletion map]++polls++tail).Nodup
  rw [List.append_assoc]
  apply List.nodup_append.mpr
  refine ⟨headUnique,joined,?_⟩
  intro first firstHere last lastHere equal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at firstHere
  rcases firstHere with rfl | rfl | rfl
  all_goals rcases List.mem_append.mp lastHere with fromPoll | fromTail
  all_goals first
    | obtain ⟨n,_,rfl⟩:=List.mem_map.mp fromPoll
      simp [controlEvent,consumerUnknownCompletion] at equal
    | simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at fromTail
      rcases fromTail with rfl | rfl <;> simp [controlEvent,consumerUnknownCompletion] at equal

/-- Real source provenance,not a new candidate condition,supplies uniqueness
of each entire mbarrier event in every complete shared history. -/
theorem complete_trace_control_events_nodup (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) :
    (mbarrierEvents (witness.graph (.stream trace memoryPlan)).events).Nodup := by
  obtain ⟨map,rounds,_,actual⟩:=complete_trace_control_source profile trace complete witness
  rw [actual]
  exact consumer_control_source_nodup map rounds

theorem complete_trace_control_event_unique (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) (first last : Nat)
    (event : Event SymbolicByte) (record : MBarrierRecord)
    (left : (witness.graph (.stream trace memoryPlan)).event? first=some event)
    (right : (witness.graph (.stream trace memoryPlan)).event? last=some event)
    (kind : event.kind=.mbarrier record) : first=last :=
  (witness.graph (.stream trace memoryPlan)).mbarrier_event_unique_of_projection_nodup
    (complete_trace_control_events_nodup profile trace complete witness) first last event record left right kind

#print axioms consumer_control_source_nodup
#print axioms complete_trace_control_events_nodup
#print axioms complete_trace_control_event_unique
end PTX.Model.Tests.TensorMapHistory
