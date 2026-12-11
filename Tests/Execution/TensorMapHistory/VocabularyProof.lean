import Tests.Execution.TensorMapHistory.OwnershipProof
import Common.Proof.Execution.State.PlainEventRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- Inventory proved from the actual source-generated event list. Async issue,
mbarrier and proxy events remain present; this is no replacement interpreter,
new legality restriction or additional Kernel precondition. -/
def HistoryEvent (event : Event SymbolicByte) : Prop :=
  match event.kind with
  | .memory _ | .proxyFence _ | .mbarrier _ | .asyncIssue _ |
      .threadStart | .threadExit | .boundary _=>True
  | _=>False

def HistoryEvents (graph : ExecutionGraph SymbolicByte) : Prop :=
  ∀ id event,graph.event? id=some event → HistoryEvent event

theorem producer_core_vocabulary (event : Event SymbolicByte) (member : event∈producerCore) :
    HistoryEvent event := by
  simp only [producerCore,producerEvents,producerReleased,MachineState.TensorMapReplaceData.events,MachineState.TensorMapReplaceData.readOperation,MachineState.TensorMapReplaceData.writeOperation,producerUpdated,producerParameters,
    producerFirst,producerStart,parameterResult,MachineState.initial,MachineState.advance,
    MachineState.emitMemory,MachineState.write,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [HistoryEvent]

theorem consumer_core_vocabulary (first second : BitVec 64) (event : Event SymbolicByte)
    (member : event∈consumerCore first second) : HistoryEvent event := by
  simp only [consumerCore,consumerEvents,consumerInvalidated,consumerSecond,
    consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,consumerArrived,
    consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,consumerStart,
    MachineState.initial,MachineState.advance,MachineState.emitMemory,MachineState.write,
    parameterResult,controlEvent,tma2DEvents,consumerEffects,descriptorEvent,newMap,oldMap,
    TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [HistoryEvent]

theorem observer_vocabulary {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (event : Event SymbolicByte) (member : event∈e.observerEvents) : HistoryEvent event := by
  obtain ⟨site,_,rfl⟩:=List.mem_map.mp member
  simp [HistoryEvent,observerEvent]

theorem actual_history_vocabulary (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    HistoryEvents (w.graph (.stream (history profile first second) memoryPlan)) := by
  intro id event selected
  have member : event∈(w.graph (.stream (history profile first second) memoryPlan)).events :=
    List.mem_iff_getElem?.mpr ⟨id,selected⟩
  rw [actual_history_events] at member
  rcases List.mem_append.mp member with producer | rest
  · exact producer_core_vocabulary event producer
  · rcases List.mem_append.mp rest with observed | rest
    · exact observer_vocabulary (producerObserved profile first second) event observed
    · rcases List.mem_append.mp rest with consumer | observed
      · exact consumer_core_vocabulary first second event consumer
      · exact observer_vocabulary (consumerObserved profile first second) event observed

theorem history_event_protocol_view (event : Event SymbolicByte) (launch : LaunchId)
    (actual : HistoryEvent event) : HistoryEvent (event.forLaunchProtocols launch) := by
  unfold Event.forLaunchProtocols
  split
  · exact actual
  · split
    · exact actual
    · simp [protocolPlaceholder,HistoryEvent]

theorem history_events_protocol_view (graph : ExecutionGraph SymbolicByte)
    (actual : HistoryEvents graph) (launch : LaunchId) :
    HistoryEvents (graph.forLaunchProtocols launch) := by
  intro id event found
  rw [ExecutionGraph.forLaunchProtocols_event] at found
  cases original : graph.event? id with
  | none=>simp [original] at found
  | some source=>
    simp only [original,Option.map_some,Option.some.injEq] at found
    subst event
    exact history_event_protocol_view source launch (actual id source original)

namespace HistoryEvents
open PTX.Model.ExecutionGraph
variable (g : PTX.Model.ExecutionGraph SymbolicByte) (plain : HistoryEvents g)
include plain

theorem no_asyncWait (id : Nat) : g.asyncWait? id=none := by
  cases he : g.event? id with
  | none => simp [asyncWait?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [HistoryEvent,asyncWait?]

theorem no_shuffle (id : Nat) : g.shuffle? id=none := by
  cases he : g.event? id with
  | none => simp [shuffle?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [HistoryEvent,shuffle?,Event.shuffle?]

theorem no_mma16816 (id : Nat) : g.mma16816? id=none := by
  cases he : g.event? id with
  | none => simp [mma16816?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [HistoryEvent,mma16816?]

theorem no_ldMatrix (id : Nat) : g.ldMatrix? id=none := by
  cases he : g.event? id with
  | none => simp [ldMatrix?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [HistoryEvent,ldMatrix?]

theorem no_wgmmaIssue (id : Nat) : g.wgmmaIssue? id=none := by
  cases he : g.event? id with
  | none => simp [wgmmaIssue?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [HistoryEvent,wgmmaIssue?]

theorem no_wgmmaControl (id : Nat) : g.wgmmaControl? id=none := by
  cases he : g.event? id with
  | none => simp [wgmmaControl?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [HistoryEvent,wgmmaControl?]

theorem no_barrierArrival (id : Nat) : g.barrierArrival? id=none := by
  cases he : g.event? id with
  | none => simp [barrierArrival?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [HistoryEvent,barrierArrival?,Event.barrierArrival?]

theorem no_barrierReturn (id : Nat) : g.barrierReturn? id=none := by
  cases he : g.event? id with
  | none => simp [barrierReturn?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [HistoryEvent,barrierReturn?,Event.barrierReturn?]

theorem no_placementRead (id : Nat) : g.placementRead? id=none := by
  cases he : g.event? id with
  | none => simp [placementRead?,he]
  | some event =>
    have hp:=plain id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [HistoryEvent,placementRead?]


end HistoryEvents
#print axioms actual_history_vocabulary
end PTX.Model.Tests.TensorMapHistory
