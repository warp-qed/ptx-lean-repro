import Common.PTX.MemoryModel.Relations.WgmmaOrdering
import Common.Proof.Execution.Collectives.AsyncEffectIdentityRules

namespace PTX.Model.ExecutionGraph

/-- The actual WGMMA issue and a bulk complete-tx issue cannot own the same
read under the original async-identity rules: their completion families differ. -/
theorem wgmma_read_no_bulk_acquiring_completion (g : ExecutionGraph SymbolicByte)
    (identities : g.AsyncIdentityRules) (matching : MBarrierMatching)
    (operation read waitId : Nat) (readOf : g.wgmmaReadOf operation read) :
    ¬g.bulkAcquiringCompletion matching read waitId := by
  intro acquired
  obtain ⟨issue,memory,issued,owned,_,_,_⟩:=readOf
  obtain ⟨point,n,record,issuePoint,issueRecord,_,issueHere,_,_,_,completion⟩:=issued
  obtain ⟨copy,waitRecord,copyOwned,_,observed,_⟩:=acquired
  obtain ⟨complete,object,ci,wi,control,waiting,wait,state,ownComplete,_⟩:=observed
  obtain ⟨copyPoint,copyRecord,address,bytes,copyControl,copyHere,copyCompletion,_⟩:=ownComplete
  have eventFact : ∃ event,g.event? read=some event := by
    obtain ⟨_,_,event,_,here,_⟩:=owned
    exact ⟨event,here⟩
  obtain ⟨event,here⟩:=eventFact
  have left:=g.async_effect_identity issue read issuePoint issueRecord event issueHere here owned
  have right:=g.async_effect_identity copy read copyPoint copyRecord event copyHere here copyOwned
  have sameIdentity : issueRecord.identity=copyRecord.identity:=
    Option.some.inj (left.symm.trans right)
  have sameIssue:=identities.unique issue copy issuePoint copyPoint issueRecord copyRecord
    issueHere copyHere sameIdentity
  subst copy
  have sameRecord : issueRecord=copyRecord:=
    congrArg Prod.snd (Option.some.inj (issueHere.symm.trans copyHere))
  rw [←sameRecord,completion] at copyCompletion
  cases copyCompletion

#print axioms wgmma_read_no_bulk_acquiring_completion
end PTX.Model.ExecutionGraph
