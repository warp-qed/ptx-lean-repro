import Common.PTX.MemoryModel.ByteGraph

namespace PTX.Model
universe u

/-- The represented memory qualifiers in PTX9.4 Table20. MMIO is not a
represented qualifier and is not implicitly admitted by this definition. -/
def ISAHasStrongMemoryQualifier (semantics : MemorySemantics) : Prop :=
  semantics = .relaxed ∨ semantics = .acquire ∨ semantics = .release ∨
    semantics = .acqRel ∨ semantics = .volatile

/-- Table20's explicit scope,with §8.4.2's system scope for volatile.
This is stated without referring to effectiveScope. -/
def ISADeclaredMemoryScope (attributes : MemoryAttributes) (scope : Scope) : Prop :=
  (attributes.semantics = .volatile ∧ scope = .sys) ∨
    (attributes.semantics ≠ .volatile ∧ attributes.scope = some scope)

def ISAStrongMemoryScope (attributes : MemoryAttributes) (scope : Scope) : Prop :=
  ISAHasStrongMemoryQualifier attributes.semantics ∧ ISADeclaredMemoryScope attributes scope

/-- §8.5 sets of participating GPU threads. CTA and cluster identities
include their grid and device; gpu scope intentionally also includes other
grids on that device. The synthetic host observer is included only at sys. -/
def ISAScopeContains (scope : Scope) (issuer target : Participant) : Prop :=
  match scope,issuer,target with
  | .sys,_,_ => True
  | .cta,.gpuThread first,.gpuThread last => first.cta = last.cta
  | .cluster,.gpuThread first,.gpuThread last => first.cta.cluster = last.cta.cluster
  | .gpu,.gpuThread first,.gpuThread last => first.cta.cluster.device = last.cta.cluster.device
  | _,_,_ => False

theorem effective_scope_iff_isa_strong_memory_scope (attributes : MemoryAttributes) (scope : Scope) :
    attributes.effectiveScope = some scope ↔ ISAStrongMemoryScope attributes scope := by
  cases h : attributes.semantics <;>
    simp [MemoryAttributes.effectiveScope,ISAStrongMemoryScope,
      ISAHasStrongMemoryQualifier,ISADeclaredMemoryScope,h,eq_comm]

theorem scope_includes_participant_iff_isa (scope : Scope) (issuer target : Participant) :
    scope.includesParticipant issuer target ↔ ISAScopeContains scope issuer target := by
  cases scope <;> cases issuer <;> cases target <;>
    simp [Scope.includesParticipant,Scope.includes,ISAScopeContains]

/-- The qualifier alone supplies a scope only for well-formed attributes;
a malformed relaxed operation with no scope is not silently made strong. -/
theorem well_formed_strong_qualifier_iff_scope (attributes : MemoryAttributes)
    (legal : attributes.wellFormed) :
    ISAHasStrongMemoryQualifier attributes.semantics ↔
      ∃ scope,attributes.effectiveScope = some scope := by
  cases h : attributes.semantics <;>
    simp_all [MemoryAttributes.wellFormed,MemoryAttributes.effectiveScope,
      ISAHasStrongMemoryQualifier]

/-- Literal first clause of §8.7 for memory operations,with §8.4/8.5
qualifier/scope membership expanded rather than assumed via effectiveScope.
The same-address/proxy and complete-interval clauses are kept separate. -/
def ISAMemoryScopeOrProgramOrder (po : Rel Nat) (first last : Nat)
    (left right : MemoryOperation Byte) : Prop :=
  po first last ∨ po last first ∨
    ∃ leftScope rightScope,
      ISAStrongMemoryScope left.attributes leftScope ∧
      ISAStrongMemoryScope right.attributes rightScope ∧
      ISAScopeContains leftScope left.issuer right.issuer ∧
      ISAScopeContains rightScope right.issuer left.issuer

theorem memory_moral_strength_iff_explicit_scopes {Byte : Type u}
    (po : Rel Nat) (first last : Nat) (left right : MemoryOperation Byte) :
    left.morallyStrong po first last right ↔
      ISAMemoryScopeOrProgramOrder po first last left right ∧
      left.attributes.proxy = right.attributes.proxy ∧
      (∀ a b,(left.read = some a ∨ left.write = some a) →
        (right.read = some b ∨ right.write = some b) →
        a.footprint.completelyOverlap b.footprint) := by
  simp only [MemoryOperation.morallyStrong,ISAMemoryScopeOrProgramOrder,
    effective_scope_iff_isa_strong_memory_scope,scope_includes_participant_iff_isa]

/-- Across devices only sys can include a GPU thread. This follows from
the actual identity fields,without assuming grids belong to one device. -/
theorem non_system_scope_excludes_other_device (scope : Scope)
    (first last : ThreadId) (notSystem : scope ≠ .sys)
    (different : first.cta.cluster.device ≠ last.cta.cluster.device) :
    ¬scope.includesParticipant (.gpuThread first) (.gpuThread last) := by
  intro includes
  cases scope with
  | sys => exact notSystem rfl
  | gpu => exact different includes
  | cluster => exact different (congrArg ClusterId.device includes)
  | cta => exact different (congrArg (fun c : CTAId => c.cluster.device) includes)

/-- GPU scope includes threads in other grids on the same device. -/
theorem gpu_scope_includes_other_grid (first last : ThreadId)
    (sameDevice : first.cta.cluster.device = last.cta.cluster.device) :
    Scope.gpu.includesParticipant (.gpuThread first) (.gpuThread last) :=
  sameDevice

#print axioms effective_scope_iff_isa_strong_memory_scope
#print axioms scope_includes_participant_iff_isa
#print axioms well_formed_strong_qualifier_iff_scope
#print axioms memory_moral_strength_iff_explicit_scopes
#print axioms non_system_scope_excludes_other_device
#print axioms gpu_scope_includes_other_grid
end PTX.Model
