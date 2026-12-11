import Tests.Execution.TensorMapHistory.ControlInventoryProof
import Tests.Execution.TensorMapHistory.LayoutProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

def initEvent : Event SymbolicByte := controlEvent 3 .relaxed (.initialize .v0 1)
def arriveEvent : Event SymbolicByte := controlEvent 5 .release (.update (.arrive 1 false 16 false) none)
def completeEvent : Event SymbolicByte :=
  ⟨.asynchronous (thread 1) 6 0 5,.mbarrier completeRecord⟩
def waitEvent : Event SymbolicByte := controlEvent 7 .acquire (.wait ⟨.primary,.parity 0,true,none⟩)
def invalidEvent : Event SymbolicByte := controlEvent 11 .relaxed .invalidate

theorem actual_init_control_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 172=some initEvent := by
  apply graph_consumer_lookup w profile first second 4
  rw [consumer_observed_events]
  rfl

theorem actual_init_record (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? 172=some initRecord := by
  simp only [ExecutionGraph.mbarrier?,actual_init_control_event,initEvent,controlEvent,initRecord]

theorem actual_arrive_control_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 174=some arriveEvent := by
  apply graph_consumer_lookup w profile first second 6
  rw [consumer_observed_events]
  rfl

theorem actual_arrive_record (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? 174=some arriveRecord := by
  simp only [ExecutionGraph.mbarrier?,actual_arrive_control_event,arriveEvent,controlEvent,arriveRecord]

theorem actual_complete_control_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 182=some completeEvent := by
  apply graph_consumer_lookup w profile first second 14
  rw [consumer_observed_events]
  rfl

theorem actual_complete_record (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? 182=some completeRecord := by
  simp only [ExecutionGraph.mbarrier?,actual_complete_control_event,completeEvent,controlEvent,completeRecord]

theorem actual_wait_control_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 183=some waitEvent := by
  apply graph_consumer_lookup w profile first second 15
  rw [consumer_observed_events]
  rfl

theorem actual_wait_record (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? 183=some waitRecord := by
  simp only [ExecutionGraph.mbarrier?,actual_wait_control_event,waitEvent,controlEvent,waitRecord]

theorem actual_invalid_control_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 186=some invalidEvent := by
  apply graph_consumer_lookup w profile first second 18
  rw [consumer_observed_events]
  rfl

theorem actual_invalid_record (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? 186=some invalidRecord := by
  simp only [ExecutionGraph.mbarrier?,actual_invalid_control_event,invalidEvent,controlEvent,invalidRecord]

theorem actual_barrier_object_layout (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Fin 181) :
    (w.graph (.stream (history profile first second) memoryPlan)).layoutAt (168+id.val) barrierAddress=
      some ⟨6,128⟩ := by
  rw [graph_consumer_layout]
  unfold SequentialMemoryPlan.layout
  have original : (memory 1).layout barrierAddress=some ⟨6,128⟩:=rfl
  rw [original]
  exact private_resolution profile first second 1 ⟨6,128⟩ (Or.inr ⟨rfl,Or.inr rfl⟩)

#print axioms actual_complete_control_event
#print axioms actual_barrier_object_layout
end PTX.Model.Tests.TensorMapHistory
