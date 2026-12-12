import Common.Proof.Correspondence.OrdinaryAnchorCorrespondence
import Common.Proof.Correspondence.OrdinaryAcquireReleaseContextRules
import Common.Proof.Correspondence.FenceSCSpecification

namespace PTX.Model.OrdinaryAnchorSpecification
variable {Byte : Type}

private theorem anchor_from_memory (graph : ExecutionGraph Byte) (id : Nat)
    (memory : MemoryOperation Byte) (found : graph.memory? id = some memory) :
    ∀ event, graph.event? id = some event → Anchor event := by
  obtain ⟨actual, actualFound, selected⟩ :=
    (OrdinaryAcquireReleaseSpecification.memory_view graph id memory).mp found
  intro event eventFound
  have same := Option.some.inj (eventFound.symm.trans actualFound)
  subst event
  cases kind : actual.kind <;> simp only [Event.memory?, kind, reduceCtorEq] at selected
  exact Or.inl ⟨_, kind⟩

private theorem anchor_from_fence (graph : ExecutionGraph Byte) (id : Nat)
    (actual : Event Byte) (scope : Scope) (found : graph.event? id = some actual)
    (forms : (∃ semantics, actual.kind = .fence semantics scope)) :
    ∀ event, graph.event? id = some event → Anchor event := by
  intro event eventFound
  have same := Option.some.inj (eventFound.symm.trans found)
  subst event
  obtain ⟨semantics, kind⟩ := forms
  exact Or.inr ⟨semantics, scope, kind⟩

theorem release_pattern_anchor (graph : ExecutionGraph Byte) (first write : Nat)
    (pattern : OrdinaryAcquireReleaseSpecification.ReleasePattern graph first write) :
    ∀ event, graph.event? first = some event → Anchor event := by
  rcases pattern with ⟨_, _, memory⟩ | ⟨_, _, fence | ⟨memory, _⟩⟩
  · obtain ⟨operation, access, found, _⟩ := memory
    exact anchor_from_memory graph first operation found
  · obtain ⟨event, scope, found, release | acqRel | sc⟩ := fence
    · exact anchor_from_fence graph first event scope found ⟨.release, release⟩
    · exact anchor_from_fence graph first event scope found ⟨.acqRel, acqRel⟩
    · exact anchor_from_fence graph first event scope found ⟨.sc, sc⟩
  · obtain ⟨operation, access, found, _⟩ := memory
    exact anchor_from_memory graph first operation found

theorem acquire_pattern_anchor (graph : ExecutionGraph Byte) (read last : Nat)
    (pattern : OrdinaryAcquireReleaseSpecification.AcquirePattern graph read last) :
    ∀ event, graph.event? last = some event → Anchor event := by
  rcases pattern with ⟨_, _, memory⟩ | ⟨_, _, fence | ⟨memory, _⟩⟩
  · obtain ⟨operation, access, found, _⟩ := memory
    exact anchor_from_memory graph last operation found
  · obtain ⟨event, scope, found, acquire | acqRel | sc⟩ := fence
    · exact anchor_from_fence graph last event scope found ⟨.acquire, acquire⟩
    · exact anchor_from_fence graph last event scope found ⟨.acqRel, acqRel⟩
    · exact anchor_from_fence graph last event scope found ⟨.sc, sc⟩
  · obtain ⟨operation, access, found, _⟩ := memory
    exact anchor_from_memory graph last operation found

/-- The previous pattern/facet comparison now uses the independent §8.7
anchor test too. All four memory/fence anchor pairings are included. -/
def Synchronizes (graph : ExecutionGraph SymbolicByte) (first last : Nat) : Prop :=
  ∃ write read,
    OrdinaryAcquireReleaseSpecification.ReleasePattern graph first write ∧
    OrdinaryAcquireReleaseSpecification.AcquirePattern graph read last ∧
    graph.toByteGraph.FacetObservation graph.po write read ∧ Strong graph first last

theorem facet_synchronizes_iff (graph : ExecutionGraph SymbolicByte)
    (ownership : graph.eventOwnership) (first last : Nat) :
    OrdinaryAcquireReleaseSpecification.FacetSynchronizes graph first last ↔
      Synchronizes graph first last := by
  constructor
  · rintro ⟨write, read, release, acquire, communication, strength⟩
    exact ⟨write, read, release, acquire, communication,
      (strong_iff graph ownership first last
        (release_pattern_anchor graph first write release)
        (acquire_pattern_anchor graph read last acquire)).mp strength⟩
  · rintro ⟨write, read, release, acquire, communication, strength⟩
    exact ⟨write, read, release, acquire, communication,
      (strong_iff graph ownership first last
        (release_pattern_anchor graph first write release)
        (acquire_pattern_anchor graph read last acquire)).mpr strength⟩

def SCFence (graph : ExecutionGraph Byte) (id : Nat) : Prop :=
  ∃ event scope, graph.event? id = some event ∧ event.kind = .fence .sc scope

private theorem sc_fence_iff (graph : ExecutionGraph Byte) (id : Nat) :
    graph.isSC id ↔ SCFence graph id := by
  constructor
  · rintro ⟨event, found, scope, kind⟩
    exact ⟨event, scope, found, kind⟩
  · rintro ⟨event, scope, found, kind⟩
    exact ⟨event, found, scope, kind⟩

private theorem sc_fence_anchor (graph : ExecutionGraph Byte) (id : Nat)
    (fence : SCFence graph id) :
    ∀ event, graph.event? id = some event → Anchor event := by
  obtain ⟨event, scope, found, kind⟩ := fence
  exact anchor_from_fence graph id event scope found ⟨.sc, kind⟩

/-- The full §8.9.3 relation, using literal SC endpoints and the independent
scope/proxy anchor predicate. No Fence-SC axiom is added. -/
structure SCOrder (graph : ExecutionGraph Byte) (order : Rel Nat) : Prop where
  irreflexive : Rel.Irreflexive order
  transitive : Rel.Transitive order
  endpoints : ∀ first last, order first last → SCFence graph first ∧ SCFence graph last
  compares : ∀ first last, first ≠ last → SCFence graph first → SCFence graph last →
    Strong graph first last → order first last ∨ order last first

theorem sc_order_iff (graph : ExecutionGraph Byte) (ownership : graph.eventOwnership)
    (order : Rel Nat) : graph.FenceSCSpecification order ↔ SCOrder graph order := by
  constructor
  · intro original
    refine ⟨original.irreflexive, original.transitive, ?_, ?_⟩
    · intro first last related
      have endpoints := original.endpoints first last related
      exact ⟨(sc_fence_iff graph first).mp endpoints.1,
        (sc_fence_iff graph last).mp endpoints.2⟩
    · intro first last distinct left right strength
      exact original.comparesStrong first last distinct
        ((sc_fence_iff graph first).mpr left) ((sc_fence_iff graph last).mpr right)
        ((strong_iff graph ownership first last (sc_fence_anchor graph first left)
          (sc_fence_anchor graph last right)).mpr strength)
  · intro independent
    refine ⟨independent.irreflexive, independent.transitive, ?_, ?_⟩
    · intro first last related
      have endpoints := independent.endpoints first last related
      exact ⟨(sc_fence_iff graph first).mpr endpoints.1,
        (sc_fence_iff graph last).mpr endpoints.2⟩
    · intro first last distinct left right strength
      have leftFence := (sc_fence_iff graph first).mp left
      have rightFence := (sc_fence_iff graph last).mp right
      exact independent.compares first last distinct leftFence rightFence
        ((strong_iff graph ownership first last (sc_fence_anchor graph first leftFence)
          (sc_fence_anchor graph last rightFence)).mp strength)

end PTX.Model.OrdinaryAnchorSpecification

namespace PTX.Model

/-- One original witness handles independent ordinary anchor comparison,
actual typed RF/RMW communication, base insertion and the full SC order,
for a single launch or the actual common stream history. -/
theorem CandidateConstraints.ordinary_anchor_correspondence (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    OrdinaryAnchorSpecification.SCOrder (witness.graph context)
      (witness.graph context).fenceSCOrder ∧
    ∀ first last,
      ((witness.graph context).acquireReleaseSW first last ↔
        OrdinaryAnchorSpecification.Synchronizes (witness.graph context) first last) ∧
      (OrdinaryAnchorSpecification.Synchronizes (witness.graph context) first last →
        witness.base context first last) := by
  refine ⟨(OrdinaryAnchorSpecification.sc_order_iff (witness.graph context)
    checks.ownership _).mp ((witness.graph context).fenceSCOrder_meets_specification
      checks.scStructure), ?_⟩
  intro first last
  have existing := checks.ordinary_facet_sync_correspondence context witness first last
  have comparison := OrdinaryAnchorSpecification.facet_synchronizes_iff
    (witness.graph context) checks.ownership first last
  exact ⟨existing.1.trans comparison, fun synchronization =>
    existing.2 (comparison.mpr synchronization)⟩

theorem Consistent.ordinary_anchor_correspondence (context : ExecutionContext)
    (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      OrdinaryAnchorSpecification.SCOrder (witness.graph context)
        (witness.graph context).fenceSCOrder ∧
      ∀ first last,
        ((witness.graph context).acquireReleaseSW first last ↔
          OrdinaryAnchorSpecification.Synchronizes (witness.graph context) first last) ∧
        (OrdinaryAnchorSpecification.Synchronizes (witness.graph context) first last →
          witness.base context first last) := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  obtain ⟨sc, synchronization⟩ := checks.ordinary_anchor_correspondence context witness
  exact ⟨witness, checks, sc, synchronization⟩

#print axioms OrdinaryAnchorSpecification.release_pattern_anchor
#print axioms OrdinaryAnchorSpecification.acquire_pattern_anchor
#print axioms OrdinaryAnchorSpecification.facet_synchronizes_iff
#print axioms OrdinaryAnchorSpecification.sc_order_iff
#print axioms CandidateConstraints.ordinary_anchor_correspondence
#print axioms Consistent.ordinary_anchor_correspondence
end PTX.Model
