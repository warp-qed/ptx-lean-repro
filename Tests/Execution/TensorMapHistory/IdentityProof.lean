import Tests.Execution.TensorMapHistory.ControlInventoryProof
import Common.Proof.Execution.Collectives.AsyncOriginGraphRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

def point (grid instruction slot : Nat) : ProgramPoint := ⟨thread grid,instruction,slot,0⟩
def producerPoints : List ProgramPoint :=
  [point 0 0 0,point 0 1 0,point 0 2 0,point 0 3 0,⟨thread 0,3,1,1⟩,point 0 4 0,point 0 5 0]
def consumerPoints : List ProgramPoint :=
  [point 1 0 0,point 1 1 0,point 1 2 0,point 1 3 0,point 1 4 0,point 1 5 0,
   point 1 6 0,point 1 6 1,point 1 7 0,point 1 9 0,point 1 10 0,point 1 11 0,point 1 12 0]
def consumerAsyncOrigins : List EventOrigin :=
  [.asynchronous (thread 1) 6 1 0,.asynchronous (thread 1) 6 0 1,
   .asynchronous (thread 1) 6 0 2,.asynchronous (thread 1) 6 0 3,
   .asynchronous (thread 1) 6 0 4,.asynchronous (thread 1) 6 0 5]

theorem producer_points : programPoints producerCore=producerPoints := rfl
theorem consumer_points (first second : BitVec 64) : programPoints (consumerCore first second)=consumerPoints := rfl
theorem producer_origins : asyncOrigins producerCore=[] := rfl
theorem consumer_origins (first second : BitVec 64) : asyncOrigins (consumerCore first second)=consumerAsyncOrigins := rfl

theorem observer_points_absent {kernel : KernelLaunch} (e : ObservedExecution kernel) :
    programPoints e.observerEvents=[] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  obtain ⟨site,_,rfl⟩:=List.mem_map.mp member
  rfl

theorem observer_origins_absent {kernel : KernelLaunch} (e : ObservedExecution kernel) :
    asyncOrigins e.observerEvents=[] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  obtain ⟨site,_,rfl⟩:=List.mem_map.mp member
  rfl

/-- The two source launches have different thread identities. The two issue
slots of the same TMA instruction are distinct,without imposing a po order. -/
theorem actual_unique_program_points (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  change (programPoints (w.graph (.stream (history profile first second) memoryPlan)).events).Nodup
  rw [actual_history_events]
  simp only [programPoints_append,observer_points_absent,producer_points,consumer_points,
    List.append_nil,List.nil_append]
  decide

theorem actual_unique_async_origins (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).uniqueAsyncOrigins := by
  apply ExecutionGraph.uniqueAsyncOrigins_of_projection_nodup
  rw [actual_history_events]
  simp only [asyncOrigins_append,observer_origins_absent,producer_origins,consumer_origins,
    List.append_nil,List.nil_append]
  decide

theorem actual_fault_free (profile : MachineProfile) (first second : BitVec 64) :
    (ExecutionContext.stream (history profile first second) memoryPlan).FaultFree := by
  intro snapshot member
  exact ExecutionCandidate.complete_faultFree snapshot.observed.execution
    ((history profile first second).snapshot_complete snapshot member (history_complete profile first second))

#print axioms actual_unique_program_points
#print axioms actual_unique_async_origins
#print axioms actual_fault_free
end PTX.Model.Tests.TensorMapHistory
