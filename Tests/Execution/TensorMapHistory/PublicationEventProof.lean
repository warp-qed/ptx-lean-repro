import Tests.Execution.TensorMapHistory.EventProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def releaseEvent : Event SymbolicByte :=
  ⟨.program ⟨thread 0,4,0,0⟩,.proxyFence ⟨.generic,.tensormap,.release,some .gpu,.global 0,none⟩⟩
def acquireEvent : Event SymbolicByte :=
  ⟨.program ⟨thread 1,2,0,0⟩,.proxyFence
    ⟨.generic,.tensormap,.acquire,some .gpu,.global 0,some (descriptorAccess newMap).footprint⟩⟩
def updateEvent : Event SymbolicByte :=
  ⟨.program ⟨thread 0,3,0,0⟩,.memory ((replacement oldMap).operation (thread 0))⟩
def descriptorIssueRecord : AsyncIssueRecord := ⟨⟨thread 1,6,1⟩,.group .bulkCopy⟩
def descriptorIssueEvent : Event SymbolicByte :=
  ⟨.program ⟨thread 1,6,1,0⟩,.asyncIssue descriptorIssueRecord⟩

theorem actual_update_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 4=some (updateEvent) := by
  apply graph_producer_lookup w profile first second 4
  rw [producer_observed_events]
  rfl

theorem actual_release_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 5=some (releaseEvent) := by
  apply graph_producer_lookup w profile first second 5
  rw [producer_observed_events]
  rfl

theorem actual_producer_exit_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 6=some (⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩) := by
  apply graph_producer_lookup w profile first second 6
  rw [producer_observed_events]
  rfl

theorem actual_producer_end_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 7=some (⟨.boundary (geometry 0).launch,.boundary .kernelEnd⟩) := by
  apply graph_producer_lookup w profile first second 7
  rw [producer_observed_events]
  rfl

theorem actual_consumer_start_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 168=some (⟨.boundary (geometry 1).launch,.boundary .kernelStart⟩) := by
  apply graph_consumer_lookup w profile first second 0
  rw [consumer_observed_events]
  rfl

theorem actual_consumer_thread_start_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 169=some (⟨.program ⟨thread 1,0,0,0⟩,.threadStart⟩) := by
  apply graph_consumer_lookup w profile first second 1
  rw [consumer_observed_events]
  rfl

theorem actual_acquire_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 171=some (acquireEvent) := by
  apply graph_consumer_lookup w profile first second 3
  rw [consumer_observed_events]
  rfl

theorem actual_descriptor_issue_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 176=some (descriptorIssueEvent) := by
  apply graph_consumer_lookup w profile first second 8
  rw [consumer_observed_events]
  rfl

theorem actual_descriptor_read_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 177=some (descriptorEvent) := by
  apply graph_consumer_lookup w profile first second 9
  rw [consumer_observed_events]
  rfl

theorem actual_update_before_release (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).po 4 5 := by
  simp [ExecutionGraph.po,ExecutionGraph.programPoint,actual_update_event,actual_release_event,
    Event.programPoint,EventOrigin.programPoint,updateEvent,releaseEvent,ProgramPoint.before]

theorem actual_release_before_exit (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).po 5 6 := by
  simp [ExecutionGraph.po,ExecutionGraph.programPoint,actual_release_event,actual_producer_exit_event,
    Event.programPoint,EventOrigin.programPoint,releaseEvent,ProgramPoint.before]

theorem actual_start_before_acquire (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).po 169 171 := by
  simp [ExecutionGraph.po,ExecutionGraph.programPoint,actual_consumer_thread_start_event,actual_acquire_event,
    Event.programPoint,EventOrigin.programPoint,acquireEvent,ProgramPoint.before]

theorem actual_acquire_before_descriptor_issue (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).po 171 176 := by
  simp [ExecutionGraph.po,ExecutionGraph.programPoint,actual_descriptor_issue_event,actual_acquire_event,
    Event.programPoint,EventOrigin.programPoint,descriptorIssueEvent,acquireEvent,ProgramPoint.before]

#print axioms actual_update_event
#print axioms actual_descriptor_read_event
#print axioms actual_acquire_before_descriptor_issue
end PTX.Model.Tests.TensorMapHistory
