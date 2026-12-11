import Tests.Execution.TensorMapHistory.InactiveProtocolProof
import Tests.Execution.TensorMapHistory.WitnessProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

def ReleaseInventory (event : Event SymbolicByte) : Prop :=
  (event.memory?=none ∨ event.hasRelease=false) ∧ ¬event.releaseFence ∧ ¬event.scFence

def GraphReleaseInventory (graph : ExecutionGraph SymbolicByte) : Prop :=
  ∀ id event,graph.event? id=some event → ReleaseInventory event

theorem producer_core_release_inventory (event : Event SymbolicByte) (member : event∈producerCore) :
    ReleaseInventory event := by
  simp only [producerCore,producerEvents,producerReleased,MachineState.TensorMapReplaceData.events,MachineState.TensorMapReplaceData.readOperation,MachineState.TensorMapReplaceData.writeOperation,producerUpdated,producerParameters,
    producerFirst,producerStart,parameterResult,MachineState.initial,MachineState.advance,
    MachineState.emitMemory,MachineState.write,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ReleaseInventory,Event.memory?,Event.releaseFence,Event.scFence,Event.hasRelease,
      MachineState.TensorMapReplaceData.operation]

theorem consumer_core_release_inventory (first second : BitVec 64) (event : Event SymbolicByte)
    (member : event∈consumerCore first second) : ReleaseInventory event := by
  simp only [consumerCore,consumerEvents,consumerInvalidated,consumerSecond,
    consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,consumerArrived,
    consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,consumerStart,
    MachineState.initial,MachineState.advance,MachineState.emitMemory,MachineState.write,
    parameterResult,controlEvent,tma2DEvents,consumerEffects,descriptorEvent,newMap,oldMap,
    TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ReleaseInventory,Event.memory?,Event.releaseFence,Event.scFence,Event.hasRelease]

theorem observer_release_inventory {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (event : Event SymbolicByte) (member : event∈e.observerEvents) : ReleaseInventory event := by
  obtain ⟨site,_,rfl⟩:=List.mem_map.mp member
  simp [ReleaseInventory,Event.memory?,Event.releaseFence,Event.scFence,Event.hasRelease,observerEvent]

theorem actual_release_inventory (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    GraphReleaseInventory (w.graph (.stream (history profile first second) memoryPlan)) := by
  intro id event selected
  have member : event∈(w.graph (.stream (history profile first second) memoryPlan)).events :=
    List.mem_iff_getElem?.mpr ⟨id,selected⟩
  rw [actual_history_events] at member
  rcases List.mem_append.mp member with producer | rest
  · exact producer_core_release_inventory event producer
  · rcases List.mem_append.mp rest with observed | rest
    · exact observer_release_inventory (producerObserved profile first second) event observed
    · rcases List.mem_append.mp rest with consumer | observed
      · exact consumer_core_release_inventory first second event consumer
      · exact observer_release_inventory (consumerObserved profile first second) event observed

theorem actual_no_release_fence (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (event : Event SymbolicByte)
    (found : (w.graph (.stream (history profile first second) memoryPlan)).event? id=some event) :
    ¬event.releaseFence := (actual_release_inventory w profile first second id event found).2.1

theorem actual_no_release_pattern (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (start write : Nat) :
    ¬(w.graph (.stream (history profile first second) memoryPlan)).ordinaryReleasePattern start write := by
  let g:=w.graph (.stream (history profile first second) memoryPlan)
  rintro (⟨same,strong,event,found,released⟩ | ⟨_,_,(⟨event,found,fence⟩ | ⟨_,event,op,access,found,memory,_,released⟩)⟩)
  · subst write
    obtain ⟨other,located,op,access,scope,memory,_⟩:=strong
    have equal : other=event:=Option.some.inj (located.symm.trans found)
    subst other
    rcases (actual_release_inventory w profile first second start event found).1 with absent | relaxed
    · rw [absent] at memory;cases memory
    · rw [relaxed] at released;cases released
  · exact actual_no_release_fence w profile first second start event found fence
  · rcases (actual_release_inventory w profile first second start event found).1 with absent | relaxed
    · rw [absent] at memory;cases memory
    · rw [relaxed] at released;cases released

theorem actual_no_async_release_pattern (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (start write : Nat) :
    ¬(w.graph (.stream (history profile first second) memoryPlan)).asyncReleasePattern start write := by
  rintro ⟨issue,event,_,_,_,found,fence⟩
  exact actual_no_release_fence w profile first second start event found fence

theorem actual_no_sc_fence (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) :
    ¬(w.graph (.stream (history profile first second) memoryPlan)).isSC id := by
  rintro ⟨event,found,fence⟩
  exact (actual_release_inventory w profile first second id event found).2.2 fence

theorem history_sc_structure (profile : MachineProfile) (first second : BitVec 64) :
    (historyGraph profile first second).SCStructure := by
  refine ⟨?_,?_,?_⟩
  · have empty : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat=>False) x y:=by
      intro x y path
      induction path with
      | edge edge=>cases edge
      | tail _ edge _=>cases edge
    exact fun id path=>empty id id path
  · intro x y edge;exact False.elim edge
  · intro x y _ left _ _
    exact False.elim (actual_no_sc_fence (historyWitness profile first second) profile first second x left)

#print axioms actual_no_release_pattern
#print axioms history_sc_structure
end PTX.Model.Tests.TensorMapHistory
