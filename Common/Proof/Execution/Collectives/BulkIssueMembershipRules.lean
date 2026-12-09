import Common.Proof.Execution.Collectives.BulkIssueProjectionRules
namespace PTX.Model

theorem Event.bulkIssueOnly?_some_eq (event actual : Event SymbolicByte)
    (selected : event.bulkIssueOnly?=some actual) : event=actual := by
  unfold Event.bulkIssueOnly? at selected
  split at selected
  · split at selected
    · exact Option.some.inj selected
    · cases selected
  · cases selected

theorem bulkIssueEvents_subset (events : List (Event SymbolicByte)) :
    bulkIssueEvents events⊆events := by
  intro event member
  obtain ⟨actual,here,selected⟩:=List.mem_filterMap.mp member
  have equal:=Event.bulkIssueOnly?_some_eq actual event selected
  simpa only [equal] using here

#print axioms bulkIssueEvents_subset
end PTX.Model
