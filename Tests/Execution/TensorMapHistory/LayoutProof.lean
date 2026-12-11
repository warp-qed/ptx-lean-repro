import Tests.Execution.TensorMapHistory.EventProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem consumer_observed_event_count (profile : MachineProfile) (first second : BitVec 64) :
    (consumerObserved profile first second).events.length=181 := by
  rw [consumer_observed_events]
  rfl

attribute [local irreducible] history

theorem graph_producer_layout (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Fin 168) :
    (w.graph (.stream (history profile first second) memoryPlan)).layoutAt id.val=
      memoryPlan.layout (history profile first second) 0 (memory 0).layout := by
  let snapshot : SequentialSnapshot:=
    ⟨(producerStage profile).launch (inputImage first second),producerObserved profile first second⟩
  let index : Fin snapshot.events.length:=⟨id.val,by
    change id.val<(producerObserved profile first second).events.length
    rw [producer_observed_event_count];exact id.isLt⟩
  let located : SequentialLocatedEvent:=⟨0,snapshot,index⟩
  have found:=(history profile first second).locate_at_stage 0 snapshot (by unfold history;rfl) index
  change (history profile first second).locate
    ((history profile first second).offset 0+id.val)=some located at found
  rw [history_first_offset,Nat.zero_add] at found
  exact memoryPlan.graph_layoutAt (history profile first second) w.rf w.co w.sc id.val located found

theorem graph_consumer_layout (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Fin 181) :
    (w.graph (.stream (history profile first second) memoryPlan)).layoutAt (168+id.val)=
      memoryPlan.layout (history profile first second) 1 (memory 1).layout := by
  let snapshot : SequentialSnapshot:=
    ⟨(consumerStage profile).launch (producerObserved profile first second).observe,
      consumerObserved profile first second⟩
  let index : Fin snapshot.events.length:=⟨id.val,by
    change id.val<(consumerObserved profile first second).events.length
    rw [consumer_observed_event_count];exact id.isLt⟩
  let located : SequentialLocatedEvent:=⟨1,snapshot,index⟩
  have found:=(history profile first second).locate_at_stage 1 snapshot (by unfold history;rfl) index
  change (history profile first second).locate
    ((history profile first second).offset 1+id.val)=some located at found
  rw [history_second_offset] at found
  exact memoryPlan.graph_layoutAt (history profile first second) w.rf w.co w.sc (168+id.val) located found

theorem descriptor_address_preserved (profile : MachineProfile) (first second : BitVec 64)
    (stage grid : Nat) (i : Fin 128) :
    memoryPlan.layout (history profile first second) stage (memory grid).layout
      (descriptorSite i).address=some ⟨0,i.val⟩ := by
  unfold SequentialMemoryPlan.layout
  rw [descriptor_site_resolved]
  exact persistent_resolution profile first second stage ⟨0,i.val⟩ (by change 0<3;decide)

theorem descriptor_W0_original (profile : MachineProfile) (first second : BitVec 64) (i : Fin 128) :
    memoryPlan.initialImage (history profile first second) ⟨0,i.val⟩=.tensorMapFragment oldMap i := by
  rw [persistent_W0 profile first second ⟨0,i.val⟩ (by change 0<3;decide)]
  simp [inputImage,i.isLt]

#print axioms graph_producer_layout
#print axioms graph_consumer_layout
#print axioms descriptor_W0_original
end PTX.Model.Tests.TensorMapHistory
