import Common.Proof.Execution.Collectives.AsyncIdentityProvenanceRules
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def issueEvents (issues : List (ProgramPoint×AsyncIssueRecord)) : List (Event SymbolicByte):=
  issues.map (fun pair=>⟨.program pair.1,.asyncIssue pair.2⟩)

theorem issue_in_issueEvents (issues : List (ProgramPoint×AsyncIssueRecord)) (point : ProgramPoint) (record : AsyncIssueRecord) :
    IssueIn (issueEvents issues) point record ↔ (point,record)∈issues:=by
  constructor
  · intro member
    obtain ⟨pair,here,equal⟩:=List.mem_map.mp member
    have pointEq:=EventOrigin.program.inj (congrArg Event.origin equal)
    have recordEq:=EventKind.asyncIssue.inj (congrArg Event.kind equal)
    have same : pair=(point,record):=Prod.ext pointEq recordEq
    simpa only [same] using here
  · intro member
    exact List.mem_map.mpr ⟨(point,record),member,rfl⟩

/-- Each fresh asynchronous effect must be associated with an actual issue in
the same emitted batch. This lemma validates identity provenance only. -/
theorem AsyncIdentityProvenance.issues_and_effects
    (issues : List (ProgramPoint×AsyncIssueRecord)) (effects : List (Event SymbolicByte))
    (owner : ∀ point record,(point,record)∈issues →
      record.identity.issuer=point.thread ∧ record.identity.instruction=point.instruction)
    (unique : ∀ point actual first last,(point,first)∈issues → (actual,last)∈issues →
      first.identity=last.identity → point=actual)
    (noIssues : ∀ point record,¬IssueIn effects point record)
    (known : ∀ event∈effects,∀ identity,event.origin.asyncIdentity?=some identity →
      ∃ point record,(point,record)∈issues ∧ record.identity=identity) :
    AsyncIdentityProvenance (issueEvents issues++effects):=by
  have issueMember (point : ProgramPoint) (record : AsyncIssueRecord) :
      IssueIn (issueEvents issues++effects) point record ↔ (point,record)∈issues:=by
    change _∈_++effects ↔ _
    rw [List.mem_append]
    constructor
    · rintro (first | last)
      · exact (issue_in_issueEvents issues point record).mp first
      · exact False.elim (noIssues point record last)
    · intro member
      exact Or.inl ((issue_in_issueEvents issues point record).mpr member)
  refine ⟨?_,?_,?_⟩
  · intro point record member;exact owner point record ((issueMember point record).mp member)
  · intro point actual first last left right same
    exact unique point actual first last ((issueMember point first).mp left) ((issueMember actual last).mp right) same
  · intro event member identity origin
    rcases List.mem_append.mp member with issue | effect
    · obtain ⟨pair,here,equal⟩:=List.mem_map.mp issue
      subst event
      cases origin
    · obtain ⟨point,record,member,same⟩:=known event effect identity origin
      exact ⟨point,record,(issueMember point record).mpr member,same⟩

theorem no_issue_of_async_origin (events : List (Event SymbolicByte))
    (asynchronous : ∀ event∈events,∃ identity,event.origin.asyncIdentity?=some identity) :
    ∀ point record,¬IssueIn events point record:=by
  intro point record member
  obtain ⟨identity,origin⟩:=asynchronous ⟨.program point,.asyncIssue record⟩ member
  cases origin

#print axioms issue_in_issueEvents
#print axioms AsyncIdentityProvenance.issues_and_effects
#print axioms no_issue_of_async_origin
end PTX.Model
