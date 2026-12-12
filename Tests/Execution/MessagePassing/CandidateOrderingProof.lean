import Tests.Execution.MessagePassing.Candidate

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem positive_point_bound (id : Nat) (point : ProgramPoint)
    (found : positiveGraph.programPoint id=some point) : 1 ≤ id ∧ id ≤ 8 := by
  have bound : id<18 := by
    cases actual : positiveGraph.event? id with
    | none => simp [ExecutionGraph.programPoint,actual] at found
    | some event => exact positive_event_bound id event actual
  have casesid : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
  rcases casesid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ExecutionGraph.programPoint,ExecutionGraph.event?,positive_events,
    positiveEvents,graphPrefix,writerEvents,readerEvents,observerEvent,Event.programPoint,
    EventOrigin.programPoint] at found
  all_goals omega

theorem positive_po_forward (x y : Nat) (ordered : positiveGraph.po x y) : x<y := by
  obtain ⟨p,q,left,right,before⟩ := ordered
  have bx := positive_point_bound x p left
  have by_ := positive_point_bound y q right
  have casesx : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 := by omega
  rcases casesx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have casesy : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 := by omega
  all_goals rcases casesy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ExecutionGraph.programPoint,ExecutionGraph.event?,positive_events,
    positiveEvents,graphPrefix,writerEvents,readerEvents,Event.programPoint,EventOrigin.programPoint] at left right
  all_goals subst p;subst q
  all_goals simp [ProgramPoint.before,thread,geometry,coord,Coord3.linear,Dim3.volume,LaunchGeometry.threadId] at before
  all_goals omega

/-- Numeric ranks justify the one concrete witness only. They impose no
ordering condition on the arbitrary executions in the universal theorem. -/
def IndexedEvent (id : Nat) (event : Event SymbolicByte) : Prop :=
  (event.kind=.threadExit → id=4 ∨ id=8) ∧
  (event.kind=.boundary .kernelEnd → id=9) ∧
  (event.kind=.boundary .kernelStart → id=0) ∧
  (event.kind=.threadStart → id=1 ∨ id=5) ∧
  (∀ launch address,event.origin=.observer launch address → 10 ≤ id) ∧
  (∀ t instruction agent slot,event.origin ≠ .asynchronous t instruction agent slot)

theorem positive_indexed (id : Nat) (event : Event SymbolicByte)
    (found : positiveGraph.event? id=some event) : IndexedEvent id event := by
  have bound := positive_event_bound id event found
  change positiveGraph.events[id]?=some event at found
  rw [positive_events] at found
  have casesid : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 ∨ id=11 ∨ id=12 ∨ id=13 ∨ id=14 ∨ id=15 ∨ id=16 ∨ id=17 := by omega
  rcases casesid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change some _ = some event at found
  all_goals cases found
  all_goals simp [IndexedEvent,positiveGraph,ForwardSingleWriterCandidate.baseGraph,
    IndependentWriterWitness.baseGraph,positiveEvents,graphPrefix,writerEvents,readerEvents,
    observerEvent,observed,domain,site]

theorem positive_completion_forward (x y : Nat) (ordered : positiveGraph.completionSW x y) : x<y := by
  rcases ordered with ⟨a,b,p,launch,left,right,_,exit,_,finish,_⟩ |
    ⟨a,b,launch,address,left,right,_,finish,observer,_⟩ |
    ⟨a,b,p,launch,left,right,_,start,_,entry,_⟩ |
    ⟨a,b,t,instruction,agent,slot,launch,left,right,asynchronous,_,_,_⟩
  · have first := (positive_indexed x a left).1 exit
    have last := (positive_indexed y b right).2.1 finish
    omega
  · have first := (positive_indexed x a left).2.1 finish
    have last := (positive_indexed y b right).2.2.2.2.1 launch address observer
    omega
  · have first := (positive_indexed x a left).2.2.1 start
    have last := (positive_indexed y b right).2.2.2.1 entry
    omega
  · exact False.elim ((positive_indexed x a left).2.2.2.2.2 t instruction agent slot asynchronous)

#print axioms positive_po_forward
#print axioms positive_completion_forward
end PTX.Model.Tests.MessagePassing
