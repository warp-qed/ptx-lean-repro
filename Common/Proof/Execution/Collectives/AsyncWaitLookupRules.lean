import Common.PTX.MemoryModel.Protocols.AsyncGroups

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

def asyncWaitEventRecord? (event : Event Byte) : Option (ProgramPoint × AsyncWait) :=
  match event.origin,event.kind with
  | .program point,.asyncWait record=>some (point,record)
  | _,_=>none

theorem async_wait_lookup_as_bind (graph : ExecutionGraph Byte) (id : Nat) :
    graph.asyncWait? id=(graph.event? id).bind asyncWaitEventRecord? := by
  cases found : graph.event? id with
  | none=>simp [asyncWait?,found]
  | some event=>
    cases origin : event.origin <;> cases kind : event.kind <;>
      simp [asyncWait?,found,origin,kind,asyncWaitEventRecord?]

#print axioms async_wait_lookup_as_bind
end PTX.Model.ExecutionGraph
