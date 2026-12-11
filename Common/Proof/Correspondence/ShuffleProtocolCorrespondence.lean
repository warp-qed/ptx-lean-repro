import Common.Proof.Correspondence.ShuffleProtocolSpecification
import Common.PTX.MemoryModel.Consistency

namespace PTX.Model.PaperShuffle

theorem event_view (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : ShuffleRecord) :
    graph.shuffle? id = some (point, record) ↔ SyncEvent graph id point record := by
  constructor
  · intro found
    unfold ExecutionGraph.shuffle? at found
    cases actual : graph.event? id with
    | none => simp [actual] at found
    | some event =>
      simp only [actual, Option.bind_some] at found
      cases event with
      | mk origin kind =>
        cases origin <;> cases kind <;> simp_all [Event.shuffle?, SyncEvent]
  · intro found
    simp [ExecutionGraph.shuffle?, Event.shuffle?, SyncEvent] at found ⊢
    rw [found]
    rfl

theorem warp_iff (first last : ThreadId) :
    ExecutionGraph.sameWarpThreads first last ↔ SameWarp first last := Iff.rfl

theorem includes_iff (control : ShuffleControl) (lane : Fin 32) :
    control.includes lane ↔ Includes control lane := Iff.rfl

/-- The protocol's finite-lane equality is equivalent to the checked ISA
integer selection,for every mode/lane and all32-bit control operands. -/
theorem source_iff (mode : ShuffleMode) (lane selected : Fin 32) (control : ShuffleControl) :
    selected = (shufflePartner mode lane control).1 ↔
      (selected.val : Int) = SourceLane mode lane control := by
  unfold SourceLane
  rw [←(ShuffleSpecification.partner_correspondence mode lane control).2]
  constructor
  · intro same
    exact congrArg (fun value : Fin 32 => (value.val : Int)) same
  · intro same
    apply Fin.ext
    omega

theorem exemption_iff (graph : ExecutionGraph SymbolicByte) (matching : ShuffleMatching)
    (thread : ThreadId) (generation : Nat) :
    graph.shuffleExitedBefore matching thread generation ↔ Exempt graph matching thread generation := by
  constructor
  · rintro ⟨⟨id, event, point, actual, origin, sameThread, kind⟩, earlier⟩
    refine ⟨?_, ?_⟩
    · cases event with
      | mk o k =>
        cases origin
        cases kind
        exact ⟨id, point, actual, sameThread⟩
    · intro id point record found sameThread
      exact earlier id point record ((event_view graph id point record).mpr found) sameThread
  · rintro ⟨⟨id, point, actual, sameThread⟩, earlier⟩
    refine ⟨⟨id, _, point, actual, rfl, sameThread, rfl⟩, ?_⟩
    intro id point record found sameThread
    exact earlier id point record ((event_view graph id point record).mp found) sameThread

theorem rules_iff (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : ShuffleMatching) : graph.ShuffleRules geometry matching ↔ FullRules graph geometry matching := by
  constructor
  · intro rules
    exact {
      ownMembership := by simpa only [event_view, includes_iff] using rules.ownMembership
      uniqueLane := by simpa only [event_view] using rules.uniqueLane
      generationOrder := by simpa only [event_view] using rules.generationOrder
      qualifiers := by simpa only [event_view, warp_iff] using rules.qualifiers
      ready := by simpa only [event_view, warp_iff, includes_iff, exemption_iff] using rules.ready
      value := by simpa only [event_view, warp_iff, source_iff, includes_iff] using rules.value }
  · intro rules
    exact {
      ownMembership := by simpa only [event_view, includes_iff] using rules.ownMembership
      uniqueLane := by simpa only [event_view] using rules.uniqueLane
      generationOrder := by simpa only [event_view] using rules.generationOrder
      qualifiers := by simpa only [event_view, warp_iff] using rules.qualifiers
      ready := by simpa only [event_view, warp_iff, includes_iff, exemption_iff] using rules.ready
      value := by simpa only [event_view, warp_iff, source_iff, includes_iff] using rules.value }

#print axioms event_view
#print axioms warp_iff
#print axioms includes_iff
#print axioms source_iff
#print axioms exemption_iff
#print axioms rules_iff
end PTX.Model.PaperShuffle

namespace PTX.Model

theorem CandidateConstraints.paper_shuffle (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    context.forEachProtocol (witness.graph context)
      (fun snapshot graph => PaperShuffle.FullRules graph snapshot.kernel.geometry witness.shuffles) := by
  cases context with
  | single observed => exact (PaperShuffle.rules_iff _ _ _).mp checks.shuffles
  | stream trace memory =>
    intro snapshot member
    exact (PaperShuffle.rules_iff _ _ _).mp (checks.shuffles snapshot member)

theorem Consistent.paper_shuffle (context : ExecutionContext) (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      context.forEachProtocol (witness.graph context)
        (fun snapshot graph => PaperShuffle.FullRules graph snapshot.kernel.geometry witness.shuffles) := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  exact ⟨witness, checks, checks.paper_shuffle context witness⟩

#print axioms CandidateConstraints.paper_shuffle
#print axioms Consistent.paper_shuffle
end PTX.Model
