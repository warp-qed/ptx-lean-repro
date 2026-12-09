import Common.Proof.Execution.Collectives.WgmmaObservedEventRules
import Common.PTX.MemoryModel.Relations.WgmmaOrdering
import Common.Proof.Execution.Collectives.AsyncProgramPointRules
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- The actual async input identity fixes its WGMMA operation's issuing
thread and dynamic instruction. It supplies no implicit issue-to-data edge. -/
theorem wgmma_read_program_source (g : ExecutionGraph Byte) (operation read : Nat)
    (event : Event Byte) (issuer : ThreadId) (instruction agent slot : Nat)
    (found : g.event? read=some event) (origin : event.origin=.asynchronous issuer instruction agent slot)
    (readOf : g.wgmmaReadOf operation read) :
    ∃ point,g.programPoint operation=some point ∧ point.thread=issuer ∧ point.instruction=instruction:=by
  obtain ⟨issue,memory,async,owned,memHere,load,attributes⟩:=readOf
  obtain ⟨point,n,record,issuePoint,issueRecord,opHere,issueHere,sameThread,sameClock,identity,completion⟩:=async
  obtain ⟨p,r,effect,hi,he,effectIdentity⟩:=owned
  have records : (p,r)=(issuePoint,issueRecord):=Option.some.inj (hi.symm.trans issueHere)
  cases records
  have sameEvent : effect=event:=Option.some.inj (he.symm.trans found)
  subst effect
  rw [origin] at effectIdentity
  change some ⟨issuer,instruction,agent⟩=some issueRecord.identity at effectIdentity
  have actualIdentity:=Option.some.inj effectIdentity
  rw [identity] at actualIdentity
  have issuerEq:=congrArg AsyncIdentity.issuer actualIdentity
  have clockEq:=congrArg AsyncIdentity.instruction actualIdentity
  have operationEvent:=g.event_of_wgmma_issue operation point n record opHere
  exact ⟨point,g.program_point_of_event operation _ point operationEvent rfl,issuerEq.symm,clockEq.symm⟩
#print axioms wgmma_read_program_source
end PTX.Model.ExecutionGraph
