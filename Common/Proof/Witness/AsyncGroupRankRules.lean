import Common.PTX.MemoryModel.Protocols.AsyncGroups
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- An actual commit strictly increases the number of committed groups
visible before a later same-thread event. Event list IDs are not used as po. -/
theorem commits_before_strict (g : ExecutionGraph Byte) (family : AsyncFamily) (commit later : Nat)
    (committed : g.isCommit commit family) (before : g.po commit later) :
    g.commitsBefore family commit<g.commitsBefore family later := by
  classical
  let earlier : Nat → Bool:=fun id=>decide (g.isCommit id family ∧ g.po id commit)
  let following : Nat → Bool:=fun id=>decide (g.isCommit id family ∧ g.po id later)
  have implies (id : Nat) (h : earlier id=true) : following id=true := by
    obtain ⟨hc,hp⟩:=of_decide_eq_true h
    exact decide_eq_true ⟨hc,g.po_transitive hp before⟩
  have filters : ((List.range g.events.length).filter following).filter earlier=
      (List.range g.events.length).filter earlier := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro id member
    cases h : earlier id
    · simp only [h,Bool.false_and]
    · rw [implies id h]
      rfl
  have actualCommit:=committed
  obtain ⟨event,point,eventHere,origin,kind⟩:=actualCommit
  have bound : commit<g.events.length := (List.getElem?_eq_some_iff.mp eventHere).1
  have member : commit∈(List.range g.events.length).filter following := by
    simp only [List.mem_filter,List.mem_range]
    exact ⟨bound,decide_eq_true ⟨committed,before⟩⟩
  have absent : ¬earlier commit := by
    intro h
    exact g.po_irreflexive commit (of_decide_eq_true h).2
  have strict:=List.length_filter_lt_length_iff_exists.mpr ⟨commit,member,absent⟩
  rw [filters] at strict
  exact strict

/-- Existence of a real commit before a wait suffices to find a first commit.
Minimality uses program-order ranks, never the list enumeration order. -/
theorem first_commit_before_wait (g : ExecutionGraph Byte) (family : AsyncFamily)
    (issue wait commit : Nat) (committed : g.isCommit commit family)
    (issued : g.po issue commit) (waited : g.po commit wait) :
    ∃ first,g.firstCommit family issue first ∧ g.po first wait ∧
      g.commitsBefore family first<g.commitsBefore family wait := by
  classical
  let property (rank : Nat) : Prop:=
    ∃ id,g.isCommit id family ∧ g.po issue id ∧ g.po id wait ∧ g.commitsBefore family id=rank
  have existsRank : ∃ rank,property rank :=
    ⟨g.commitsBefore family commit,commit,committed,issued,waited,rfl⟩
  obtain ⟨first,firstCommit,issueFirst,firstWait,rank⟩:=Nat.find_spec existsRank
  refine ⟨first,⟨firstCommit,issueFirst,?_⟩,firstWait,
    g.commits_before_strict family first wait firstCommit firstWait⟩
  rintro ⟨middle,middleCommit,issueMiddle,middleFirst⟩
  have smaller:=g.commits_before_strict family middle first middleCommit middleFirst
  have middleWait:=g.po_transitive middleFirst firstWait
  have minimum:=Nat.find_min' existsRank
    (show property (g.commitsBefore family middle) from ⟨middle,middleCommit,issueMiddle,middleWait,rfl⟩)
  omega

theorem required_group_zero_of_commit (g : ExecutionGraph Byte) (issue wait commit : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) (waitPoint : ProgramPoint) (waitRecord : AsyncWait)
    (issueHere : g.asyncIssue? issue=some (point,record))
    (waitHere : g.asyncWait? wait=some (waitPoint,waitRecord))
    (completion : record.completion=.group waitRecord.family) (pending : waitRecord.pending=0)
    (committed : g.isCommit commit waitRecord.family)
    (issued : g.po issue commit) (waited : g.po commit wait) :
    g.requiredGroup issue wait := by
  obtain ⟨first,firstCommit,firstWait,rank⟩:=
    g.first_commit_before_wait waitRecord.family issue wait commit committed issued waited
  refine ⟨point,record,waitPoint,waitRecord,first,issueHere,waitHere,completion,firstCommit,firstWait,?_⟩
  simpa only [pending,Nat.add_zero] using rank

#print axioms commits_before_strict
#print axioms first_commit_before_wait
#print axioms required_group_zero_of_commit
end PTX.Model.ExecutionGraph
