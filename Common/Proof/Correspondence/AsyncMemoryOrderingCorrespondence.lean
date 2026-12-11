import Common.Proof.Correspondence.AsyncMemoryOrderingSpecification
import Common.Proof.Execution.Collectives.AsyncIssueIncomingRules

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

theorem async_issue_iff_raw (g : ExecutionGraph Byte) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) :
    g.asyncIssue? id=some (point,record) ↔ g.ISAAsyncIssueAt id point record := by
  constructor
  · exact g.event_of_async_issue id point record
  · intro raw
    simp only [ISAAsyncIssueAt] at raw
    simp [asyncIssue?,raw]

theorem async_data_iff_raw (g : ExecutionGraph Byte) (issue effect : Nat) (operation : MemoryOperation Byte) :
    (g.asyncEffectOf issue effect ∧ g.memory? effect=some operation) ↔
    ∃ point record,g.ISAAsyncIssueAt issue point record ∧ g.ISAAsyncDataAt record.identity effect operation := by
  constructor
  · rintro ⟨⟨point,record,event,issued,found,identity⟩,memory⟩
    refine ⟨point,record,(g.async_issue_iff_raw issue point record).mp issued,?_⟩
    cases event with
    | mk origin kind =>
      have actual : (Event.mk origin kind).memory?=some operation := by
        simpa only [memory?,found,Option.bind_some] using memory
      cases origin with
      | asynchronous issuer instruction agent slot =>
        have same : (⟨issuer,instruction,agent⟩ : AsyncIdentity)=record.identity := Option.some.inj identity
        cases kind <;> simp only [Event.memory?,Option.some.injEq] at actual
        all_goals try { contradiction }
        subst operation
        exact ⟨issuer,instruction,agent,slot,found,same.symm⟩
      | _ => simp [EventOrigin.asyncIdentity?] at identity
  · rintro ⟨point,record,issued,issuer,instruction,agent,slot,found,identity⟩
    refine ⟨⟨point,record,_,(g.async_issue_iff_raw issue point record).mpr issued,found,?_⟩,?_⟩
    · simp only [EventOrigin.asyncIdentity?,Option.some.injEq]
      exact identity.symm
    · simp [memory?,found,Event.memory?]

theorem async_issue_data_iff_specification (g : ExecutionGraph Byte) (identities : g.AsyncIdentityRules)
    (issue effect : Nat) : g.asyncIssueOrder issue effect ↔ g.ISAAsyncIssueDataOrder issue effect := by
  constructor
  · rintro ⟨effectOf,data,point,record,issued,notWgmma⟩
    obtain ⟨operation,memory⟩ := Option.isSome_iff_exists.mp data
    obtain ⟨actualPoint,actualRecord,actualIssue,actualData⟩ := (g.async_data_iff_raw issue effect operation).mp ⟨effectOf,memory⟩
    have same := Option.some.inj (issued.symm.trans ((g.async_issue_iff_raw issue actualPoint actualRecord).mpr actualIssue))
    have pointSame : point=actualPoint := congrArg Prod.fst same
    have recordSame : record=actualRecord := congrArg Prod.snd same
    subst actualPoint;subst actualRecord
    have owner := identities.issueOwner issue point record issued
    exact ⟨point,record,operation,actualIssue,owner.1,owner.2,actualData,notWgmma⟩
  · rintro ⟨point,record,operation,issued,_,_,data,notWgmma⟩
    have raw := (g.async_data_iff_raw issue effect operation).mpr ⟨point,record,issued,data⟩
    exact ⟨raw.1,by rw [raw.2];rfl,point,record,(g.async_issue_iff_raw issue point record).mpr issued,notWgmma⟩

theorem async_data_of_known_issue (g : ExecutionGraph Byte) (issue effect : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) (operation : MemoryOperation Byte)
    (issued : g.asyncIssue? issue=some (point,record))
    (belongs : g.asyncEffectOf issue effect) (memory : g.memory? effect=some operation) :
    g.ISAAsyncDataAt record.identity effect operation := by
  obtain ⟨actualPoint,actualRecord,actualIssue,actualData⟩ :=
    (g.async_data_iff_raw issue effect operation).mp ⟨belongs,memory⟩
  have same := Option.some.inj (issued.symm.trans
    ((g.async_issue_iff_raw issue actualPoint actualRecord).mpr actualIssue))
  have recordSame : record=actualRecord := congrArg Prod.snd same
  simpa only [recordSame] using actualData

theorem copy_read_write_iff_specification (g : ExecutionGraph Byte) (identities : g.AsyncIdentityRules)
    (read write : Nat) : g.copyReadWriteOrder read write ↔ g.ISACopyReadWriteOrder read write := by
  constructor
  · rintro ⟨issue,point,record,readOperation,writeOperation,issued,copy,readOf,writeOf,different,
      readMemory,reading,writeMemory,writing⟩
    have owner := identities.issueOwner issue point record issued
    exact ⟨issue,point,record,readOperation,writeOperation,(g.async_issue_iff_raw issue point record).mp issued,
      owner.1,owner.2,copy,different,
      g.async_data_of_known_issue issue read point record readOperation issued readOf readMemory,reading,
      g.async_data_of_known_issue issue write point record writeOperation issued writeOf writeMemory,writing⟩
  · rintro ⟨issue,point,record,readOperation,writeOperation,issued,_,_,copy,different,
      readData,reading,writeData,writing⟩
    have readRaw := (g.async_data_iff_raw issue read readOperation).mpr ⟨point,record,issued,readData⟩
    have writeRaw := (g.async_data_iff_raw issue write writeOperation).mpr ⟨point,record,issued,writeData⟩
    exact ⟨issue,point,record,readOperation,writeOperation,(g.async_issue_iff_raw issue point record).mpr issued,
      copy,readRaw.1,writeRaw.1,different,readRaw.2,reading,writeRaw.2,writing⟩

#print axioms async_data_iff_raw
#print axioms async_issue_data_iff_specification
#print axioms copy_read_write_iff_specification
end PTX.Model.ExecutionGraph
