import Common.PTX.MemoryModel.Protocols.AsyncGroups

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

def asyncIssueEventRecord? (event : Event Byte) : Option (ProgramPoint × AsyncIssueRecord) :=
  match event.origin,event.kind with
  | .program point,.asyncIssue record=>some (point,record)
  | _,_=>none

theorem async_issue_lookup_as_bind (graph : ExecutionGraph Byte) (id : Nat) :
    graph.asyncIssue? id=(graph.event? id).bind asyncIssueEventRecord? := by
  cases found : graph.event? id with
  | none=>simp [asyncIssue?,found]
  | some event=>
    cases origin : event.origin <;> cases kind : event.kind <;>
      simp [asyncIssue?,found,origin,kind,asyncIssueEventRecord?]

#print axioms async_issue_lookup_as_bind
end PTX.Model.ExecutionGraph
