import Common.PTX.MemoryModel.Protocols.AsyncGroups
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

theorem program_point_of_event (g : ExecutionGraph Byte) (id : Nat)
    (event : Event Byte) (point : ProgramPoint)
    (found : g.event? id=some event) (origin : event.origin=.program point) :
    g.programPoint id=some point := by
  simp [programPoint,found,Event.programPoint,origin,EventOrigin.programPoint]

theorem async_issue_program_point (g : ExecutionGraph Byte) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : g.asyncIssue? id=some (point,record)) :
    g.programPoint id=some point := by
  unfold asyncIssue? at found
  cases eventHere : g.event? id with
  | none=>simp [eventHere] at found
  | some event=>
    cases origin : event.origin <;> cases kind : event.kind <;>
      simp_all [programPoint,Event.programPoint,EventOrigin.programPoint]

theorem async_wait_program_point (g : ExecutionGraph Byte) (id : Nat)
    (point : ProgramPoint) (record : AsyncWait)
    (found : g.asyncWait? id=some (point,record)) :
    g.programPoint id=some point := by
  unfold asyncWait? at found
  cases eventHere : g.event? id with
  | none=>simp [eventHere] at found
  | some event=>
    cases origin : event.origin <;> cases kind : event.kind <;>
      simp_all [programPoint,Event.programPoint,EventOrigin.programPoint]

theorem po_of_instruction_lt (g : ExecutionGraph Byte) (first last : Nat)
    (a b : ProgramPoint) (firstHere : g.programPoint first=some a) (lastHere : g.programPoint last=some b)
    (thread : a.thread=b.thread) (before : a.instruction<b.instruction) :
    g.po first last :=
  ⟨a,b,firstHere,lastHere,thread,Or.inl before⟩

#print axioms program_point_of_event
#print axioms async_issue_program_point
#print axioms async_wait_program_point
#print axioms po_of_instruction_lt
end PTX.Model.ExecutionGraph
