import Common.Proof.Correspondence.MmaFragmentSpecification

namespace PTX.Model.PaperMma

def SyncEvent (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : Mma16816Record) : Prop :=
  graph.event? id = some ⟨.program point, .mma16816 record⟩

def Group (graph : ExecutionGraph SymbolicByte) (matching : Mma16816Matching)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record) (group : Mma16816Group) : Prop :=
  ∀ lane, SyncEvent graph (group.id lane) (group.point lane) (group.record lane) ∧
    (group.point lane).thread.cta = point.thread.cta ∧
    (group.point lane).thread.warp = point.thread.warp ∧
    (group.point lane).thread.lane = lane ∧
    matching.generation (group.id lane) = matching.generation id ∧
    (group.record lane).format = record.format ∧ (group.record lane).pc = record.pc

/-- Matrix product at the independently stated ISA fragment coordinates.
Input hypotheses describe matrices represented by actual group fragments;
they are not hypotheses about the result Oracle or any Kernel Pre. -/
def Result (members : Fin 32 → Mma16816Record) (lane : Fin 32) (output : Fin 4 → ℝ) : Prop :=
  ∀ (a : Fin 16 → Fin 16 → ℝ) (b c : Fin 16 → Fin 8 → ℝ),
    (∀ lane element, (members lane).a element =
      a (MmaFragmentSpecification.aPosition lane element).row
        (MmaFragmentSpecification.aPosition lane element).column) →
    (∀ lane element, (members lane).b element =
      b (MmaFragmentSpecification.bPosition lane element).row
        (MmaFragmentSpecification.bPosition lane element).column) →
    (∀ lane element, (members lane).accumulator element =
      c (MmaFragmentSpecification.cPosition lane element).row
        (MmaFragmentSpecification.cPosition lane element).column) →
    ∀ element, output element = realFinSum 16 (fun k =>
      a (MmaFragmentSpecification.cPosition lane element).row k *
        b k (MmaFragmentSpecification.cPosition lane element).column) +
      c (MmaFragmentSpecification.cPosition lane element).row
        (MmaFragmentSpecification.cPosition lane element).column

/-- All five synchronous matching fields. Memory synchronization and IEEE
rounding are not added to the paper's real-number matrix abstraction. -/
structure FullRules (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : Mma16816Matching) : Prop where
  form : ∀ id point record, SyncEvent graph id point record → record.format.isHalf = true
  complete : ∀ id point record, SyncEvent graph id point record →
    ∃ group, Group graph matching id point record group ∧
      ∀ lane, (group.point lane).thread ∈ geometry.threads
  unique : ∀ a b p q ra rb, SyncEvent graph a p ra → SyncEvent graph b q rb →
    p.thread = q.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q ra rb, SyncEvent graph a p ra → SyncEvent graph b q rb →
    graph.po a b → matching.generation a < matching.generation b
  result : ∀ id point record group, SyncEvent graph id point record →
    Group graph matching id point record group → Result group.record point.thread.lane record.result

theorem event_view (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : Mma16816Record) :
    graph.mma16816? id = some (point, record) ↔ SyncEvent graph id point record := by
  constructor
  · intro found
    unfold ExecutionGraph.mma16816? at found
    cases actual : graph.event? id with
    | none => simp [actual] at found
    | some event =>
        cases event with
        | mk origin kind =>
            cases origin <;> cases kind <;> simp_all [SyncEvent]
  · intro found
    unfold SyncEvent at found
    simp only [ExecutionGraph.mma16816?, found]

theorem group_iff (graph : ExecutionGraph SymbolicByte) (matching : Mma16816Matching)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record) (group : Mma16816Group) :
    graph.validMma16816Group matching id point record group ↔ Group graph matching id point record group := by
  simp only [ExecutionGraph.validMma16816Group, Group, event_view]

/-- The reverse direction constructs all three matrices from actual input
fragments. Consequently the matrix-input implications cannot pass vacuously
because of an inconsistent choice of abstract matrices. -/
theorem result_iff (members : Fin 32 → Mma16816Record) (lane : Fin 32)
    (output : Fin 4 → ℝ) :
    (∀ element, output element = mma16816Expected members lane element) ↔ Result members lane output := by
  constructor
  · intro result a b c ha hb hc element
    exact (result element).trans
      (MmaFragmentSpecification.expected_is_isa_product members a b c ha hb hc lane element)
  · intro result
    let a := mma16816AValue members
    let b := mma16816BValue members
    let c : Fin 16 → Fin 8 → ℝ := fun row column =>
      let owner := mma16816COwner row column
      (members owner.1).accumulator owner.2
    have ha : ∀ lane element, (members lane).a element =
        a (MmaFragmentSpecification.aPosition lane element).row
          (MmaFragmentSpecification.aPosition lane element).column := by
      intro lane element
      simp only [a, mma16816AValue, ← MmaFragmentSpecification.a_correspondence,
        mma16816A_owner_unique]
    have hb : ∀ lane element, (members lane).b element =
        b (MmaFragmentSpecification.bPosition lane element).row
          (MmaFragmentSpecification.bPosition lane element).column := by
      intro lane element
      simp only [b, mma16816BValue, ← MmaFragmentSpecification.b_correspondence,
        mma16816B_owner_unique]
    have hc : ∀ lane element, (members lane).accumulator element =
        c (MmaFragmentSpecification.cPosition lane element).row
          (MmaFragmentSpecification.cPosition lane element).column := by
      intro lane element
      simp only [c, ← MmaFragmentSpecification.c_correspondence, mma16816C_owner_unique]
    intro element
    exact (result a b c ha hb hc element).trans
      (MmaFragmentSpecification.expected_is_isa_product members a b c ha hb hc lane element).symm

theorem rules_iff (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : Mma16816Matching) : graph.Mma16816Protocol geometry matching ↔ FullRules graph geometry matching := by
  constructor
  · intro rules
    exact {
      form := by simpa only [event_view] using rules.form
      complete := by simpa only [event_view, group_iff] using rules.complete
      unique := by simpa only [event_view] using rules.unique
      generationOrder := by simpa only [event_view] using rules.generationOrder
      result := by simpa only [event_view, group_iff, result_iff] using rules.result }
  · intro rules
    exact {
      form := by simpa only [event_view] using rules.form
      complete := by simpa only [event_view, group_iff] using rules.complete
      unique := by simpa only [event_view] using rules.unique
      generationOrder := by simpa only [event_view] using rules.generationOrder
      result := by simpa only [event_view, group_iff, result_iff] using rules.result }

#print axioms event_view
#print axioms group_iff
#print axioms result_iff
#print axioms rules_iff
end PTX.Model.PaperMma

namespace PTX.Model

theorem CandidateConstraints.paper_mma (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    context.forEachProtocol (witness.graph context)
      (fun snapshot graph => PaperMma.FullRules graph snapshot.kernel.geometry witness.mma) := by
  cases context with
  | single observed => exact (PaperMma.rules_iff _ _ _).mp checks.mma
  | stream trace memory =>
      intro snapshot member
      exact (PaperMma.rules_iff _ _ _).mp (checks.mma snapshot member)

theorem Consistent.paper_mma (context : ExecutionContext) (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      context.forEachProtocol (witness.graph context)
        (fun snapshot graph => PaperMma.FullRules graph snapshot.kernel.geometry witness.mma) := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  exact ⟨witness, checks, checks.paper_mma context witness⟩

#print axioms CandidateConstraints.paper_mma
#print axioms Consistent.paper_mma
end PTX.Model
