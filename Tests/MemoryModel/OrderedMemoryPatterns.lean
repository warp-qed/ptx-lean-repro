import Common.Proof.Execution.State.OrderedMemoryPatternRules

namespace PTX.Tests.OrderedMemoryPatterns
open PTX.Model

def ctaA : CTAId := ⟨⟨0,0,0⟩,0⟩
def ctaB : CTAId := ⟨⟨0,0,1⟩,0⟩
def producer : ThreadId := ⟨ctaA,0,⟨0,by decide⟩⟩
def consumer : ThreadId := ⟨ctaB,0,⟨0,by decide⟩⟩
def point (thread : ThreadId) (instruction : Nat) : ProgramPoint :=
  ⟨thread,instruction,0,0⟩

def access (otherAlias : Bool) : MemoryAccess (BitVec 8) :=
  ⟨⟨.global 0,if otherAlias then 64 else 0,4,
    by decide,by cases otherAlias <;> decide⟩,fun _=>0⟩

def store (semantics : MemorySemantics) (scope : Scope)
    (proxy : Proxy) (otherAlias : Bool) : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread producer,.store,⟨semantics,some scope,proxy⟩,none,some (access otherAlias)⟩

def load (thread : ThreadId) (semantics : MemorySemantics) (scope : Scope)
    (proxy : Proxy) (otherAlias : Bool) : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread,.load,⟨semantics,some scope,proxy⟩,some (access otherAlias),none⟩

/-- Both virtual aliases map to the same four physical bytes. These are
relation-level regressions, not extra Kernel or complete-candidate claims. -/
def layout : Layout := fun address =>
  if address.space=.global 0 then some ⟨0,address.offset.toNat % 64⟩ else none

def releaseGraph (otherAlias : Bool) (proxy : Proxy) : ExecutionGraph (BitVec 8) :=
  ⟨[⟨.program (point producer 0),.memory (store .release .cta .generic false)⟩,
    ⟨.program (point producer 1),.memory (store .relaxed .gpu proxy otherAlias)⟩],
    layout,fun _=>0,fun _ _ _=>False,fun _ _ _=>False,fun _ _=>False,none⟩

def acquireGraph (otherAlias : Bool) (proxy : Proxy) : ExecutionGraph (BitVec 8) :=
  ⟨[⟨.program (point producer 0),.memory (load producer .relaxed .cta .generic false)⟩,
    ⟨.program (point producer 1),.memory (load producer .acquire .gpu proxy otherAlias)⟩],
    layout,fun _=>0,fun _ _ _=>False,fun _ _ _=>False,fun _ _=>False,none⟩

theorem aliases_have_same_physical_start :
    layout ⟨.global 0,0⟩=layout ⟨.global 0,64⟩ := rfl

/-- PO removes mutual-scope requirements inside the sequence. It does not
remove either the otherAlias identity or the memory-method proxy condition. -/
theorem release_sequence_exact_guard (otherAlias : Bool) (proxy : Proxy) :
    (releaseGraph otherAlias proxy).ordinaryReleasePattern 0 1 ↔
      otherAlias=false ∧ proxy=.generic := by
  have before : (releaseGraph otherAlias proxy).po 0 1 :=
    ⟨point producer 0,point producer 1,rfl,rfl,rfl,by decide⟩
  have strongWrite : (releaseGraph otherAlias proxy).strongWrite 1 :=
    ⟨_,rfl,_,access otherAlias,.gpu,rfl,rfl,rfl⟩
  have comparison := (releaseGraph otherAlias proxy).ordinary_release_continuation_iff
    0 1 _ _ (store .release .cta .generic false) (store .relaxed .gpu proxy otherAlias)
    (access false) before rfl rfl rfl rfl rfl rfl strongWrite
  rw [comparison]
  cases otherAlias <;> cases proxy <;>
    simp [store,access,Footprint.completelyOverlap]

theorem acquire_sequence_exact_guard (otherAlias : Bool) (proxy : Proxy) :
    (acquireGraph otherAlias proxy).ordinaryAcquirePattern 0 1 ↔
      otherAlias=false ∧ proxy=.generic := by
  have before : (acquireGraph otherAlias proxy).po 0 1 :=
    ⟨point producer 0,point producer 1,rfl,rfl,rfl,by decide⟩
  have strongRead : (acquireGraph otherAlias proxy).strongRead 0 :=
    ⟨_,rfl,_,access false,.cta,rfl,rfl,by decide,rfl⟩
  have comparison := (acquireGraph otherAlias proxy).ordinary_acquire_continuation_iff
    0 1 _ _ (load producer .relaxed .cta .generic false)
    (load producer .acquire .gpu proxy otherAlias)
    (access otherAlias) before rfl rfl rfl rfl rfl rfl strongRead
  rw [comparison]
  cases otherAlias <;> cases proxy <;>
    simp [load,access,Footprint.completelyOverlap]

/-- Same physical location alone does not change the otherAlias-local
release/acquire sequences into a proxy fence. -/
theorem physical_alias_does_not_form_sequences :
    ¬(releaseGraph true .generic).ordinaryReleasePattern 0 1 ∧
    ¬(acquireGraph true .generic).ordinaryAcquirePattern 0 1 := by
  simp [release_sequence_exact_guard,acquire_sequence_exact_guard]

/-- A real ordinary fence can publish a later strong write at a different
address: it is not subject to the memory-anchor same-location restriction. -/
def releaseFenceGraph : ExecutionGraph (BitVec 8) :=
  {releaseGraph true .generic with events:=
    [⟨.program (point producer 0),.fence .release .cta⟩,
     ⟨.program (point producer 1),.memory (store .relaxed .gpu .generic true)⟩]}

theorem fence_release_has_different_address_continuation :
    releaseFenceGraph.ordinaryReleasePattern 0 1 := by
  exact Or.inr
    ⟨⟨point producer 0,point producer 1,rfl,rfl,rfl,by decide⟩,
     ⟨_,rfl,_,access true,.gpu,rfl,rfl,rfl⟩,
     Or.inl ⟨_,rfl,.release,.cta,rfl,rfl⟩⟩

def scopeGraph (leftScope rightScope : Scope) : ExecutionGraph (BitVec 8) :=
  ⟨[⟨.program (point producer 0),.memory (store .release leftScope .generic false)⟩,
    ⟨.program (point consumer 0),.memory (load consumer .acquire rightScope .generic false)⟩],
    layout,fun _=>0,fun _ _ _=>False,fun _ _ _=>False,fun _ _=>False,none⟩

private theorem scopeGraph_strength_iff (leftScope rightScope : Scope) :
    (scopeGraph leftScope rightScope).strong 0 1 ↔
      leftScope.includesParticipant (.gpuThread producer) (.gpuThread consumer) ∧
      rightScope.includesParticipant (.gpuThread consumer) (.gpuThread producer) := by
  simp [ExecutionGraph.strong,ExecutionGraph.event?,scopeGraph,Event.morallyStrong,
    Event.memory?,MemoryOperation.morallyStrong,MemoryAttributes.effectiveScope,
    store,load,access,Footprint.completelyOverlap,ExecutionGraph.po,
    ExecutionGraph.programPoint,Event.programPoint,EventOrigin.programPoint,
    ProgramPoint.before,point,producer,consumer,ctaA,ctaB]

theorem both_anchor_scopes_are_required :
    ¬(scopeGraph .cta .gpu).acquireReleaseSW 0 1 ∧
    ¬(scopeGraph .gpu .cta).acquireReleaseSW 0 1 := by
  constructor
  all_goals
    rintro ⟨write,read,_,_,_,strength⟩
    rw [scopeGraph_strength_iff] at strength
    simp [Scope.includesParticipant,Scope.includes,producer,consumer,ctaA,ctaB] at strength

def reduction : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread producer,.reduction,⟨.relaxed,some .gpu,.generic⟩,
    some (access false),some (access false)⟩
def reductionGraph : ExecutionGraph (BitVec 8) :=
  ⟨[⟨.program (point producer 0),.memory reduction⟩,
    ⟨.program (point producer 1),.fence .acquire .gpu⟩],
    layout,fun _=>0,fun _ _ _=>False,fun _ _ _=>False,fun _ _=>False,none⟩

theorem reduction_then_acquire_fence_is_not_acquire_pattern :
    ¬reductionGraph.ordinaryAcquirePattern 0 1 :=
  reductionGraph.reduction_not_ordinary_acquire 0 1 _ reduction rfl rfl rfl

#print axioms release_sequence_exact_guard
#print axioms acquire_sequence_exact_guard
#print axioms physical_alias_does_not_form_sequences
#print axioms fence_release_has_different_address_continuation
#print axioms both_anchor_scopes_are_required
#print axioms reduction_then_acquire_fence_is_not_acquire_pattern
end PTX.Tests.OrderedMemoryPatterns
