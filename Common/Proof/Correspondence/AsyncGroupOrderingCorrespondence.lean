import Common.Proof.Correspondence.AsyncMemoryOrderingCorrespondence

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}
set_option maxHeartbeats 1000000

theorem async_wait_iff_raw (g : ExecutionGraph Byte) (id : Nat)
    (point : ProgramPoint) (record : AsyncWait) :
    g.asyncWait? id=some (point,record) ↔ g.event? id=some ⟨.program point,.asyncWait record⟩ := by
  constructor
  · intro found
    unfold asyncWait? at found
    cases eventHere : g.event? id with
    | none => simp [eventHere] at found
    | some event =>
      rcases event with ⟨origin,kind⟩
      cases origin <;> cases kind <;> simp_all
  · intro raw
    simp [asyncWait?,raw]

theorem async_commit_iff_raw (g : ExecutionGraph Byte) (id : Nat) (family : AsyncFamily) :
    g.isCommit id family ↔ g.ISAAsyncCommitAt id family := by
  constructor
  · rintro ⟨⟨origin,kind⟩,point,found,owner,commit⟩
    dsimp only at owner commit
    subst origin;subst kind
    exact ⟨point,found⟩
  · rintro ⟨point,found⟩
    exact ⟨_,point,found,rfl,rfl⟩

private theorem finite_commits_count (n : Nat) (predicate : Nat → Prop) [DecidablePred predicate] :
    ((List.range n).filter (fun index=>decide (predicate index))).length =
      ((Finset.range n).filter predicate).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,Finset.range_add_one]
    by_cases selected : predicate n
    · simp [List.filter_append,Finset.filter_insert,selected,ih,Finset.mem_filter]
    · simp [List.filter_append,Finset.filter_insert,selected,ih]

theorem commits_before_eq_specification (g : ExecutionGraph Byte) (family : AsyncFamily) (id : Nat) :
    g.commitsBefore family id=g.ISACommittedBefore family id := by
  classical
  unfold commitsBefore ISACommittedBefore
  simpa only [g.async_commit_iff_raw] using finite_commits_count g.events.length
    (fun commit=>g.isCommit commit family ∧ g.po commit id)

theorem first_commit_iff_specification (g : ExecutionGraph Byte) (family : AsyncFamily) (issue commit : Nat) :
    g.firstCommit family issue commit ↔ g.ISAFirstCommitAfter family issue commit := by
  simp only [firstCommit,ISAFirstCommitAfter,g.async_commit_iff_raw]
  constructor
  · rintro ⟨committed,afterIssue,noMiddle⟩
    exact ⟨committed,afterIssue,fun middle actual first last=>noMiddle ⟨middle,actual,first,last⟩⟩
  · rintro ⟨committed,afterIssue,noMiddle⟩
    exact ⟨committed,afterIssue,by rintro ⟨middle,actual,first,last⟩;exact noMiddle middle actual first last⟩

/-- Completion is the exact actual committed-group count,including empty
groups and the read-only/full distinction; list positions add no ordering. -/
theorem group_completion_iff_specification (g : ExecutionGraph Byte) (identities : g.AsyncIdentityRules)
    (effect wait : Nat) : g.groupCompletionOrder effect wait ↔ g.ISAGroupCompletionOrder effect wait := by
  constructor
  · rintro ⟨issue,waitPoint,waitRecord,operation,required,effectOf,waited,memory,completion⟩
    obtain ⟨point,record,actualWaitPoint,actualWait,commit,issued,actualWaited,family,first,before,rank⟩ := required
    have same := Option.some.inj (waited.symm.trans actualWaited)
    have pointSame : waitPoint=actualWaitPoint := congrArg Prod.fst same
    have recordSame : waitRecord=actualWait := congrArg Prod.snd same
    subst actualWaitPoint;subst actualWait
    have owner := identities.issueOwner issue point record issued
    refine ⟨issue,point,record,waitPoint,waitRecord,commit,operation,
      (g.async_issue_iff_raw issue point record).mp issued,owner.1,owner.2,
      (g.async_wait_iff_raw wait waitPoint waitRecord).mp waited,family,
      (g.first_commit_iff_specification waitRecord.family issue commit).mp first,before,?_,
      g.async_data_of_known_issue issue effect point record operation issued effectOf memory,completion⟩
    simpa only [g.commits_before_eq_specification] using rank
  · rintro ⟨issue,point,record,waitPoint,waitRecord,commit,operation,
      issued,_,_,waited,family,first,before,rank,data,completion⟩
    have actualIssue := (g.async_issue_iff_raw issue point record).mpr issued
    have actualWait := (g.async_wait_iff_raw wait waitPoint waitRecord).mpr waited
    have actualData := (g.async_data_iff_raw issue effect operation).mpr ⟨point,record,issued,data⟩
    refine ⟨issue,waitPoint,waitRecord,operation,?_,actualData.1,actualWait,actualData.2,completion⟩
    refine ⟨point,record,waitPoint,waitRecord,commit,actualIssue,actualWait,family,
      (g.first_commit_iff_specification waitRecord.family issue commit).mpr first,before,?_⟩
    simpa only [g.commits_before_eq_specification] using rank

#print axioms commits_before_eq_specification
#print axioms first_commit_iff_specification
#print axioms group_completion_iff_specification
end PTX.Model.ExecutionGraph
