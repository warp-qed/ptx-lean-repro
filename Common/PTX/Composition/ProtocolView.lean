import Common.PTX.Observation.Observation

namespace PTX.Model
universe u

/-- Original launch identity, including asynchronous and logical API agents. -/
def EventOrigin.owningLaunch : EventOrigin → LaunchId
  | .program point=>point.thread.launch
  | .asynchronous thread _ _ _=>thread.launch
  | .observer launch _ | .boundary launch=>launch

/-- A nonmemory placeholder preserves global indices without inventing a
program point, memory operation or kernel start/end boundary. -/
def protocolPlaceholder (launch : LaunchId) : Event Byte :=
  ⟨.boundary launch,.boundary .synchronizedObservation⟩

/-- A protocol view keeps ALL memory events from ALL launches, and every
event of this launch. Only foreign nonmemory control/collective events are
hidden. This is a derived graph view, never an acceptance predicate. -/
def Event.forLaunchProtocols {Byte : Type u} (event : Event Byte) (launch : LaunchId) :
    Event Byte :=
  if event.memory?.isSome then event
  else if event.origin.owningLaunch=launch then event else protocolPlaceholder launch

namespace Event
variable {Byte : Type u}

theorem forLaunchProtocols_of_memory (event : Event Byte) (launch : LaunchId)
    (operation : MemoryOperation Byte) (memory : event.memory?=some operation) :
    event.forLaunchProtocols launch=event := by
  simp [forLaunchProtocols,memory]

theorem forLaunchProtocols_of_launch (event : Event Byte) (launch : LaunchId)
    (owner : event.origin.owningLaunch=launch) :
    event.forLaunchProtocols launch=event := by
  simp [forLaunchProtocols,owner]

theorem forLaunchProtocols_memory (event : Event Byte) (launch : LaunchId) :
    (event.forLaunchProtocols launch).memory?=event.memory? := by
  cases memory : event.memory? with
  | none=>
    by_cases owner : event.origin.owningLaunch=launch
    · simp [forLaunchProtocols,memory,owner]
    · simp only [forLaunchProtocols,memory,Option.isSome_none,Bool.false_eq_true,ite_false]
      rw [if_neg owner]
      rfl
  | some operation=>simp [forLaunchProtocols,memory]

theorem forLaunchProtocols_programPoint_source (event : Event Byte) (launch : LaunchId)
    (point : ProgramPoint) (actual : (event.forLaunchProtocols launch).programPoint=some point) :
    event.programPoint=some point := by
  unfold forLaunchProtocols at actual
  split at actual
  · exact actual
  · split at actual
    · exact actual
    · simp [protocolPlaceholder,programPoint,EventOrigin.programPoint] at actual

theorem forLaunchProtocols_nonmemory_point_launch (event : Event Byte) (launch : LaunchId)
    (point : ProgramPoint) (memory : (event.forLaunchProtocols launch).memory?=none)
    (actual : (event.forLaunchProtocols launch).programPoint=some point) :
    point.thread.launch=launch := by
  rw [forLaunchProtocols_memory] at memory
  simp only [forLaunchProtocols,memory,Option.isSome_none,Bool.false_eq_true,ite_false] at actual
  split at actual
  next owner=>
    cases origin : event.origin with
    | program original=>
      have same : original=point := by
        simpa [programPoint,origin,EventOrigin.programPoint] using actual
      subst point
      simpa [origin,EventOrigin.owningLaunch] using owner
    | asynchronous | observer | boundary=>
      simp [programPoint,origin,EventOrigin.programPoint] at actual
  next owner=>
    simp [protocolPlaceholder,programPoint,EventOrigin.programPoint] at actual
end Event

namespace ExecutionGraph
variable {Byte : Type u}

/-- Same shared memory,relations and global event identities;only the
foreign nonmemory protocol vocabulary is hidden from a launch's checker. -/
def forLaunchProtocols (graph : ExecutionGraph Byte) (launch : LaunchId) :
    ExecutionGraph Byte :=
  {graph with events:=graph.events.map (fun event=>event.forLaunchProtocols launch)}

theorem forLaunchProtocols_event (graph : ExecutionGraph Byte) (launch : LaunchId) (id : Nat) :
    (graph.forLaunchProtocols launch).event? id=
      (graph.event? id).map (fun event=>event.forLaunchProtocols launch) := by
  simp [forLaunchProtocols,event?,List.getElem?_map]

theorem forLaunchProtocols_length (graph : ExecutionGraph Byte) (launch : LaunchId) :
    (graph.forLaunchProtocols launch).events.length=graph.events.length := by
  simp [forLaunchProtocols]

theorem forLaunchProtocols_memory (graph : ExecutionGraph Byte) (launch : LaunchId) (id : Nat) :
    (graph.forLaunchProtocols launch).memory? id=graph.memory? id := by
  simp only [memory?,forLaunchProtocols_event]
  cases graph.event? id with
  | none=>rfl
  | some event=>exact Event.forLaunchProtocols_memory event launch

theorem forLaunchProtocols_byteGraph (graph : ExecutionGraph Byte) (launch : LaunchId) :
    (graph.forLaunchProtocols launch).toByteGraph=graph.toByteGraph := by
  change ByteGraph.mk graph.layout graph.initial (graph.forLaunchProtocols launch).memory?
    graph.rf graph.co graph.eventLayouts=ByteGraph.mk graph.layout graph.initial graph.memory? graph.rf graph.co graph.eventLayouts
  congr 1
  funext id
  exact forLaunchProtocols_memory graph launch id

theorem forLaunchProtocols_programPoint_memory (graph : ExecutionGraph Byte) (launch : LaunchId)
    (id : Nat) (operation : MemoryOperation Byte) (memory : graph.memory? id=some operation) :
    (graph.forLaunchProtocols launch).programPoint id=graph.programPoint id := by
  cases found : graph.event? id with
  | none=>simp [memory?,found] at memory
  | some event=>
    have actual : event.memory?=some operation := by simpa [memory?,found] using memory
    simp only [programPoint,forLaunchProtocols_event,found,Option.map_some,Option.bind_some,
      Event.forLaunchProtocols_of_memory event launch operation actual]

theorem forLaunchProtocols_programPoint_source (graph : ExecutionGraph Byte) (launch : LaunchId)
    (id : Nat) (point : ProgramPoint)
    (actual : (graph.forLaunchProtocols launch).programPoint id=some point) :
    graph.programPoint id=some point := by
  cases found : graph.event? id with
  | none=>simp [programPoint,forLaunchProtocols_event,found] at actual
  | some event=>
    simp only [programPoint,forLaunchProtocols_event,found,Option.map_some,Option.bind_some] at actual
    simpa [programPoint,found] using
      Event.forLaunchProtocols_programPoint_source event launch point actual

theorem forLaunchProtocols_po_memory (graph : ExecutionGraph Byte) (launch : LaunchId)
    (first last : Nat) (left right : MemoryOperation Byte)
    (firstMemory : graph.memory? first=some left) (lastMemory : graph.memory? last=some right) :
    (graph.forLaunchProtocols launch).po first last ↔ graph.po first last := by
  simp only [po,forLaunchProtocols_programPoint_memory graph launch first left firstMemory,
    forLaunchProtocols_programPoint_memory graph launch last right lastMemory]

theorem forLaunchProtocols_po_subset (graph : ExecutionGraph Byte) (launch : LaunchId)
    (first last : Nat) (ordered : (graph.forLaunchProtocols launch).po first last) :
    graph.po first last := by
  obtain ⟨left,right,firstPoint,lastPoint,before⟩:=ordered
  exact ⟨left,right,forLaunchProtocols_programPoint_source graph launch first left firstPoint,
    forLaunchProtocols_programPoint_source graph launch last right lastPoint,before⟩

#print axioms forLaunchProtocols_byteGraph
#print axioms forLaunchProtocols_po_memory
#print axioms forLaunchProtocols_po_subset

/-- Only nonmemory control events need launch ownership for identity.
Memory events are retained even when issued by another launch. -/
def ControlsInLaunch (graph : ExecutionGraph Byte) (launch : LaunchId) : Prop :=
  ∀ event∈graph.events,event.memory?=none → event.origin.owningLaunch=launch

theorem forLaunchProtocols_eq_self (graph : ExecutionGraph Byte) (launch : LaunchId)
    (owned : graph.ControlsInLaunch launch) :
    graph.forLaunchProtocols launch=graph := by
  have sameEvents : graph.events.map (fun event=>event.forLaunchProtocols launch)=graph.events := by
    calc
      graph.events.map (fun event=>event.forLaunchProtocols launch)=graph.events.map id := by
        apply List.map_congr_left
        intro event member
        cases memory : event.memory? with
        | none=>exact Event.forLaunchProtocols_of_launch event launch (owned event member memory)
        | some operation=>exact Event.forLaunchProtocols_of_memory event launch operation memory
      _=graph.events:=List.map_id graph.events
  simp only [forLaunchProtocols,sameEvents]

/-- Every retained nonmemory program event belongs to the checked launch;
foreign memory operations remain visible in the shared byte graph. -/
theorem forLaunchProtocols_nonmemory_point_launch (graph : ExecutionGraph Byte) (launch : LaunchId)
    (id : Nat) (point : ProgramPoint)
    (memory : (graph.forLaunchProtocols launch).memory? id=none)
    (actual : (graph.forLaunchProtocols launch).programPoint id=some point) :
    point.thread.launch=launch := by
  cases found : graph.event? id with
  | none=>simp [programPoint,forLaunchProtocols_event,found] at actual
  | some event=>
    simp only [programPoint,forLaunchProtocols_event,found,Option.map_some,Option.bind_some] at actual
    have empty : (event.forLaunchProtocols launch).memory?=none := by
      simpa only [ExecutionGraph.memory?,forLaunchProtocols_event,found,
        Option.map_some,Option.bind_some] using memory
    exact Event.forLaunchProtocols_nonmemory_point_launch event launch point empty actual

#print axioms forLaunchProtocols_eq_self
#print axioms forLaunchProtocols_nonmemory_point_launch
end ExecutionGraph
end PTX.Model
