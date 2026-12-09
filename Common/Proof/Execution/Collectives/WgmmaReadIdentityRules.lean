import Common.Proof.Execution.Collectives.WgmmaReadSourceRules
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}
theorem wgmma_read_identity
    (g : ExecutionGraph Byte) (operation : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : g.wgmmaIssue? operation=some (point,⟨n,record⟩))
    (read : Nat) (readOf : g.wgmmaReadOf operation read)
    (event : Event Byte) (here : g.event? read=some event) :
    event.origin.asyncIdentity?=some ⟨point.thread,point.instruction,0⟩ := by
  obtain ⟨issue,memory,async,owned,memHere,load,attributes⟩:=readOf
  obtain ⟨actualPoint,shape,actualRecord,issuePoint,issueRecord,opHere,issueHere,
    sameThread,sameClock,identity,completion⟩:=async
  have pointEq:=congrArg Prod.fst (Option.some.inj (opHere.symm.trans found))
  dsimp only [Prod.fst] at pointEq
  rw [pointEq] at identity
  obtain ⟨p,r,effect,hi,he,effectIdentity⟩:=owned
  have records : (p,r)=(issuePoint,issueRecord):=Option.some.inj (hi.symm.trans issueHere)
  cases records
  have sameEvent : effect=event:=Option.some.inj (he.symm.trans here)
  subst effect
  exact effectIdentity.trans (congrArg some identity)
#print axioms wgmma_read_identity
end PTX.Model.ExecutionGraph
