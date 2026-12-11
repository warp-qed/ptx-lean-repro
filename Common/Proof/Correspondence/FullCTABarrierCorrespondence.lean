import Common.Proof.Correspondence.FullCTABarrierSpecification
import Common.PTX.MemoryModel.Consistency

namespace PTX.Model.PaperCTA
universe u
variable {Byte : Type u}

/-- Query views recover the exact actual event, not an arbitrary event with
matching resource or a generation chosen by the comparison proof. -/
theorem arrival_view (g : ExecutionGraph Byte) (id : Nat) (point : ProgramPoint) (use : BarrierUse) :
    g.barrierArrival? id = some (point, use) ↔ Arrival g id point use := by
  constructor
  · intro found
    obtain ⟨event, actual, origin, kind⟩ := g.arrival_info id point use found
    cases event with
    | mk o k =>
      cases origin
      cases kind
      exact actual
  · intro found
    simp [ExecutionGraph.barrierArrival?, Event.barrierArrival?, Arrival] at found ⊢
    rw [found]
    rfl

theorem return_view (g : ExecutionGraph Byte) (id : Nat) (point : ProgramPoint) (use : BarrierUse) :
    g.barrierReturn? id = some (point, use) ↔ Return g id point use := by
  constructor
  · intro found
    obtain ⟨event, actual, origin, kind⟩ := g.return_info id point use found
    cases event with
    | mk o k =>
      cases origin
      cases kind
      exact actual
  · intro found
    simp [ExecutionGraph.barrierReturn?, Event.barrierReturn?, Return] at found ⊢
    rw [found]
    rfl

theorem arrived_iff (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (thread : ThreadId) (resource generation id : Nat) :
    g.arrivalOf matching thread resource generation id ↔
      Arrived g matching thread resource generation id := by
  simp only [ExecutionGraph.arrivalOf, Arrived, arrival_view]

theorem exemption_iff (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (thread : ThreadId) (resource generation : Nat) :
    g.exitedBeforeGeneration matching thread resource generation ↔
      Exempt g matching thread resource generation := by
  constructor
  · rintro ⟨⟨id, event, point, actual, origin, sameThread, kind⟩, earlier⟩
    refine ⟨?_, ?_⟩
    · cases event with
      | mk o k =>
        cases origin
        cases kind
        exact ⟨id, point, actual, sameThread⟩
    · intro id point use found sameThread sameResource
      exact earlier id point use ((arrival_view g id point use).mpr found) sameThread sameResource
  · rintro ⟨⟨id, point, actual, sameThread⟩, earlier⟩
    refine ⟨⟨id, _, point, actual, rfl, sameThread, rfl⟩, ?_⟩
    intro id point use found sameThread sameResource
    exact earlier id point use ((arrival_view g id point use).mp found) sameThread sameResource

theorem synchronization_iff (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (arrival ret : Nat) :
    g.barrierSW matching arrival ret ↔ Synchronizes g matching arrival ret := by
  constructor
  · rintro ⟨firstEvent, lastEvent, first, last, useA, useR,
      ha, hr, oa, orr, ka, kr, cta, resource, generation⟩
    refine ⟨first, last, useA, useR, ?_, ?_, cta, resource, generation⟩
    · apply (arrival_view g arrival first useA).mp
      simp [ExecutionGraph.barrierArrival?, Event.barrierArrival?, ha, oa, ka]
    · apply (return_view g ret last useR).mp
      simp [ExecutionGraph.barrierReturn?, Event.barrierReturn?, hr, orr, kr]
  · rintro ⟨first, last, useA, useR, ha, hr, cta, resource, generation⟩
    exact ⟨_, _, first, last, useA, useR, ha, hr, rfl, rfl, rfl, rfl, cta, resource, generation⟩

/-- All core obligations are interpreted on the same graph and generation
map, including exact call pairing and the real exit exemption. -/
theorem of_model (g : ExecutionGraph Byte) (geometry : LaunchGeometry)
    (matching : BarrierMatching) (rules : g.FullCTABarrierRules geometry matching) :
    FullRules g geometry matching where
  resourceBounds := by simpa only [arrival_view] using rules.resourceBounds
  ownArrival := by simpa only [return_view, arrived_iff] using rules.ownArrival
  uniqueArrival := by simpa only [arrival_view] using rules.uniqueArrival
  generationOrder := by simpa only [arrival_view] using rules.generationOrder
  ready := by simpa only [return_view, arrived_iff, exemption_iff] using rules.ready
  sameInvocation := by
    simpa only [ExecutionGraph.PairedBarrierReturns, return_view, arrival_view] using rules.pairedReturn

/-- The named-count field is vacuous only in this explicitly stated full-CTA
scope. It is not dropped from the retained common consistency predicate. -/
theorem to_model (g : ExecutionGraph Byte) (geometry : LaunchGeometry)
    (matching : BarrierMatching) (uncounted : UncountedReturns g)
    (rules : FullRules g geometry matching) : g.FullCTABarrierRules geometry matching where
  resourceBounds := by simpa only [arrival_view] using rules.resourceBounds
  ownArrival := by simpa only [return_view, arrived_iff] using rules.ownArrival
  uniqueArrival := by simpa only [arrival_view] using rules.uniqueArrival
  generationOrder := by simpa only [arrival_view] using rules.generationOrder
  ready := by simpa only [return_view, arrived_iff, exemption_iff] using rules.ready
  namedCountReady := by
    intro ret point use n found named
    have omitted := uncounted ret point use ((return_view g ret point use).mp found)
    rw [omitted] at named
    cases named
  pairedReturn := by
    simpa only [ExecutionGraph.PairedBarrierReturns, return_view, arrival_view] using rules.sameInvocation

theorem full_rules_iff (g : ExecutionGraph Byte) (geometry : LaunchGeometry)
    (matching : BarrierMatching) (uncounted : UncountedReturns g) :
    g.FullCTABarrierRules geometry matching ↔ FullRules g geometry matching :=
  ⟨of_model g geometry matching, to_model g geometry matching uncounted⟩

#print axioms arrival_view
#print axioms return_view
#print axioms arrived_iff
#print axioms exemption_iff
#print axioms synchronization_iff
#print axioms of_model
#print axioms to_model
#print axioms full_rules_iff
end PTX.Model.PaperCTA

namespace PTX.Model

/-- Single launches and stream protocol projections reuse the actual SAME22
candidate witness. No independent matching or kernel-specific model is added. -/
theorem CandidateConstraints.paper_full_cta (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    context.forEachProtocol (witness.graph context)
      (fun snapshot graph => PaperCTA.FullRules graph snapshot.kernel.geometry witness.barriers) := by
  cases context with
  | single observed => exact PaperCTA.of_model _ _ _ checks.barriers
  | stream trace memory =>
    intro snapshot member
    exact PaperCTA.of_model _ _ _ (checks.barriers snapshot member)

theorem Consistent.paper_full_cta (context : ExecutionContext) (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      context.forEachProtocol (witness.graph context)
        (fun snapshot graph => PaperCTA.FullRules graph snapshot.kernel.geometry witness.barriers) := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  exact ⟨witness, checks, checks.paper_full_cta context witness⟩

#print axioms CandidateConstraints.paper_full_cta
#print axioms Consistent.paper_full_cta
end PTX.Model
