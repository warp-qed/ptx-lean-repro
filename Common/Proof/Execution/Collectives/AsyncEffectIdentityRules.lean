import Common.PTX.MemoryModel.Protocols.AsyncGroups
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- An actual effect of a given actual issue retains precisely that issue's
recorded async identity. No provenance or uniqueness premise is manufactured. -/
theorem async_effect_identity (graph : ExecutionGraph Byte) (issue effect : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) (event : Event Byte)
    (issueHere : graph.asyncIssue? issue=some (point,record))
    (eventHere : graph.event? effect=some event) (owned : graph.asyncEffectOf issue effect) :
    event.origin.asyncIdentity?=some record.identity:=by
  obtain ⟨actualPoint,actualRecord,actualEvent,actualIssue,actualHere,identity⟩:=owned
  have pairs : (actualPoint,actualRecord)=(point,record):=Option.some.inj (actualIssue.symm.trans issueHere)
  have events : actualEvent=event:=Option.some.inj (actualHere.symm.trans eventHere)
  obtain ⟨pointEq,recordEq⟩:=Prod.mk.inj pairs
  simpa only [events,recordEq] using identity

#print axioms async_effect_identity
end PTX.Model.ExecutionGraph
