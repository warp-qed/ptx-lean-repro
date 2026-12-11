import Common.Proof.Execution.Collectives.BulkByteTransport
import Common.Proof.Correspondence.MemoryStrengthSpecification
import Common.PTX.MemoryModel.Axioms.MemoryAxioms

namespace PTX.Model

/-- PTX9.4 §9.7.10.28.4.1: relaxed.b128 accesses are naturally aligned
sixteen-byte strong memory elements in the async proxy. This specification
states the operation fields directly, without using bulkCopyChunk or its
attribute constructor. Weak copies are deliberately outside this claim. -/
def ISARelaxedBulkElement (scope : Scope) (operation : MemoryOperation SymbolicByte) : Prop :=
  operation.attributes.semantics = .relaxed ∧
  operation.attributes.scope = some scope ∧ operation.attributes.proxy = .async ∧
  ((operation.kind = .load ∧ operation.write = none ∧
      ∃ access, operation.read = some access ∧ access.footprint.size = 16 ∧
        access.footprint.base.toNat % 16 = 0) ∨
   (operation.kind = .store ∧ operation.read = none ∧
      ∃ access, operation.write = some access ∧ access.footprint.size = 16 ∧
        access.footprint.base.toNat % 16 = 0))

/-- Classification follows the full successful chunk sequence, not an
assumption about the intended payload or the nominal alignment of its input. -/
theorem MachineState.relaxed_bulk_events_are_b128_elements
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (source destination : BitVec 64) (chunks query : Nat)
    (events : List (Event SymbolicByte)) (scope : Scope)
    (semantics : spec.semantics = .relaxed scope)
    (success : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks =
      .ok (query, events)) (event : Event SymbolicByte) (member : event ∈ events) :
    ∃ operation, event.memory? = some operation ∧ ISARelaxedBulkElement scope operation := by
  obtain ⟨chunk, firstQuery, payload, read, write, _, _, _, hr, hw, hrs, hws, _, kind⟩ :=
    s.bulkCopyChunks_event_data_provenance geometry thread environment oracle spec
      source destination chunks query events success event member
  have readAligned : read.footprint.base.toNat % 16 = 0 := by
    obtain ⟨address, _, _, base, _, _, _, _, aligned, _⟩ :=
      MachineState.makeMemoryAccess_sound environment (geometry.threadId thread) spec.route.source
        (source + BitVec.ofNat 64 (16 * chunk)) payload 16 read hr
    simpa only [base] using aligned
  have writeAligned : write.footprint.base.toNat % 16 = 0 := by
    obtain ⟨address, _, _, base, _, _, _, _, aligned, _⟩ :=
      MachineState.makeMemoryAccess_sound environment (geometry.threadId thread) spec.route.destination
        (destination + BitVec.ofNat 64 (16 * chunk)) payload 16 write hw
    simpa only [base] using aligned
  rcases kind with rfl | rfl
  · refine ⟨_, rfl, ?_⟩
    refine ⟨?_, ?_, ?_, Or.inl ⟨rfl, rfl, read, rfl, hrs, readAligned⟩⟩ <;>
      simp [semantics, BulkCopySemantics.attributes]
  · refine ⟨_, rfl, ?_⟩
    refine ⟨?_, ?_, ?_, Or.inr ⟨rfl, rfl, write, rfl, hws, writeAligned⟩⟩ <;>
      simp [semantics, BulkCopySemantics.attributes]

/-- The b128 element uses the same strong-memory classifier as ordinary
operations. Its width does not make the actual operation weak or bytewise. -/
theorem ISARelaxedBulkElement.strong_scope (scope : Scope)
    (operation : MemoryOperation SymbolicByte) (element : ISARelaxedBulkElement scope operation) :
    operation.attributes.effectiveScope = some scope := by
  apply (effective_scope_iff_isa_strong_memory_scope operation.attributes scope).2
  exact ⟨Or.inl element.1, Or.inr ⟨by simp [element.1], element.2.1⟩⟩

/-- Actual element events are classified by the retained public strong-read
or strong-write predicate. Atomicity still uses moral strength of the pair
and the original no-mixed-size-race guard, not this classifier alone. -/
theorem ISARelaxedBulkElement.event_strong (scope : Scope)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (actual : event.memory? = some operation) (element : ISARelaxedBulkElement scope operation) :
    event.strongRead ∨ event.strongWrite := by
  rcases element.2.2.2 with ⟨kind, _, access, read, _, _⟩ | ⟨kind, _, access, write, _, _⟩
  · exact Or.inl ⟨operation, access, scope, actual, read, by simp [kind], element.strong_scope scope operation⟩
  · exact Or.inr ⟨operation, access, scope, actual, write, element.strong_scope scope operation⟩

#print axioms MachineState.relaxed_bulk_events_are_b128_elements
#print axioms ISARelaxedBulkElement.strong_scope
#print axioms ISARelaxedBulkElement.event_strong
end PTX.Model
