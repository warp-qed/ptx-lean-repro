import Common.Proof.Correspondence.AsyncGroupOrderingCorrespondence
import Common.PTX.MemoryModel.Consistency

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

/-- Only the asynchronous generators are expanded here. The supplied
synchronization remains unchanged; this is not a new definition of proxy cause. -/
def ISAAsyncBaseGenerators (g : ExecutionGraph Byte) (synchronization : Rel Nat) (first last : Nat) : Prop :=
  g.po first last ∨ synchronization first last ∨
    g.ISAAsyncIssueDataOrder first last ∨ g.ISACopyReadWriteOrder first last ∨ g.ISAGroupCompletionOrder first last

def ISAAsyncBase (g : ExecutionGraph Byte) (synchronization : Rel Nat) : Rel Nat :=
  Rel.TC (g.ISAAsyncBaseGenerators synchronization)

def retainedCopySynchronization (g : ExecutionGraph Byte) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) : Rel Nat := fun first last=>
  g.ordinarySW barriers first last ∨ g.copyAwareAcquireReleaseSW mbarriers first last ∨
    g.mbarrierPhaseSW mbarriers first last

theorem copy_base_iff_raw_async_order (g : ExecutionGraph Byte) (identities : g.AsyncIdentityRules)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (first last : Nat) :
    g.copyAwareBaseCausality barriers mbarriers first last ↔
      g.ISAAsyncBase (g.retainedCopySynchronization barriers mbarriers) first last := by
  have generator (x y : Nat) : (g.po x y ∨ g.copyAwareOrder barriers mbarriers x y) ↔
      g.ISAAsyncBaseGenerators (g.retainedCopySynchronization barriers mbarriers) x y := by
    simp only [copyAwareOrder,ISAAsyncBaseGenerators,retainedCopySynchronization,
      g.async_issue_data_iff_specification identities,g.copy_read_write_iff_specification identities,
      g.group_completion_iff_specification identities,or_assoc]
  constructor
  · intro path
    exact Rel.tc_mono (fun x y edge=>(generator x y).mp edge) path
  · intro path
    exact Rel.tc_mono (fun x y edge=>(generator x y).mpr edge) path

/-- The existing WGMMA fence generator is retained verbatim, outside the
ordinary-copy expansion. No issue order is manufactured for WGMMA. -/
def ISAAsyncBaseWithWgmmaFence (g : ExecutionGraph Byte) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) : Rel Nat :=
  Rel.TC (Rel.union (g.ISAAsyncBase (g.retainedCopySynchronization barriers mbarriers)) g.wgmmaProxyFenceOrder)

theorem wgmma_base_eq_raw_async_order (g : ExecutionGraph Byte) (identities : g.AsyncIdentityRules)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    g.wgmmaAwareBaseCausality barriers mbarriers=g.ISAAsyncBaseWithWgmmaFence barriers mbarriers := by
  have same : g.copyAwareBaseCausality barriers mbarriers=
      g.ISAAsyncBase (g.retainedCopySynchronization barriers mbarriers) := by
    funext first last
    exact propext (g.copy_base_iff_raw_async_order identities barriers mbarriers first last)
  simp only [wgmmaAwareBaseCausality,ISAAsyncBaseWithWgmmaFence,same]

theorem async_effect_issue_unique (g : ExecutionGraph Byte) (identities : g.AsyncIdentityRules)
    (first last effect : Nat) (left : g.asyncEffectOf first effect) (right : g.asyncEffectOf last effect) :
    first=last := by
  obtain ⟨p,ra,ea,issuedA,eventA,identityA⟩ := left
  obtain ⟨q,rb,eb,issuedB,eventB,identityB⟩ := right
  have sameEvent := Option.some.inj (eventA.symm.trans eventB)
  subst eb
  have same : ra.identity=rb.identity := Option.some.inj (identityA.symm.trans identityB)
  exact identities.unique first last p q ra rb issuedA issuedB same

/-- This excludes only a direct intrinsic read→write edge between DISTINCT
copies. Waits,barriers,communication and ordinary po can still order them. -/
theorem distinct_copies_no_intrinsic_read_write (g : ExecutionGraph Byte) (identities : g.AsyncIdentityRules)
    (first last read write : Nat) (left : g.asyncEffectOf first read) (right : g.asyncEffectOf last write)
    (different : first≠last) : ¬g.copyReadWriteOrder read write := by
  rintro ⟨issue,point,record,readOperation,writeOperation,_,_,readOf,writeOf,_⟩
  have a := g.async_effect_issue_unique identities first issue read left readOf
  have b := g.async_effect_issue_unique identities last issue write right writeOf
  exact different (a.trans b.symm)

theorem nonmemory_effect_no_issue_order (g : ExecutionGraph Byte) (issue effect : Nat)
    (control : g.memory? effect=none) : ¬g.asyncIssueOrder issue effect := by
  rintro ⟨_,memory,_⟩
  simp [control] at memory
end ExecutionGraph

/-- SAME graph and witness in both single and stream contexts. Stream API
and logical output-cut edges remain in the exact original outer closure. -/
noncomputable def ConsistencyWitness.rawAsyncReferenceBase (witness : ConsistencyWitness)
    (context : ExecutionContext) : Rel Nat :=
  match context with
  | .single _ => (witness.graph context).ISAAsyncBaseWithWgmmaFence witness.barriers witness.mbarriers
  | .stream trace _ => Rel.TC (Rel.union
      ((witness.graph context).ISAAsyncBaseWithWgmmaFence witness.barriers witness.mbarriers)
      (Rel.union trace.apiSW trace.outputCutSW))

theorem CandidateConstraints.async_base_correspondence {context : ExecutionContext} {witness : ConsistencyWitness}
    (constraints : CandidateConstraints context witness) :
    witness.base context=witness.rawAsyncReferenceBase context := by
  have same := (witness.graph context).wgmma_base_eq_raw_async_order constraints.asyncIdentities
    witness.barriers witness.mbarriers
  cases context <;> simp only [ConsistencyWitness.base,ConsistencyWitness.rawAsyncReferenceBase] <;> rw [same]

theorem CandidateConstraints.async_ordering_correspondence {context : ExecutionContext} {witness : ConsistencyWitness}
    (constraints : CandidateConstraints context witness) (first last : Nat) :
    ((witness.graph context).asyncIssueOrder first last ↔ (witness.graph context).ISAAsyncIssueDataOrder first last) ∧
    ((witness.graph context).copyReadWriteOrder first last ↔ (witness.graph context).ISACopyReadWriteOrder first last) ∧
    ((witness.graph context).groupCompletionOrder first last ↔ (witness.graph context).ISAGroupCompletionOrder first last) :=
  ⟨(witness.graph context).async_issue_data_iff_specification constraints.asyncIdentities first last,
    (witness.graph context).copy_read_write_iff_specification constraints.asyncIdentities first last,
    (witness.graph context).group_completion_iff_specification constraints.asyncIdentities first last⟩

/-- One witness handles ALL event pairs in either actual execution context.
The unconditional async identity component supplies the ownership facts;
no Kernel Pre,Complete,expected Oracle or output is added. -/
theorem Consistent.raw_async_ordering {context : ExecutionContext} (consistent : Consistent context) :
    ∃ witness,CandidateConstraints context witness ∧
      witness.base context=witness.rawAsyncReferenceBase context ∧
      ∀ first last,
        ((witness.graph context).asyncIssueOrder first last ↔ (witness.graph context).ISAAsyncIssueDataOrder first last) ∧
        ((witness.graph context).copyReadWriteOrder first last ↔ (witness.graph context).ISACopyReadWriteOrder first last) ∧
        ((witness.graph context).groupCompletionOrder first last ↔ (witness.graph context).ISAGroupCompletionOrder first last) := by
  obtain ⟨witness,constraints⟩ := consistent.2
  exact ⟨witness,constraints,constraints.async_base_correspondence,
    fun first last=>constraints.async_ordering_correspondence first last⟩

#print axioms ExecutionGraph.copy_base_iff_raw_async_order
#print axioms ExecutionGraph.distinct_copies_no_intrinsic_read_write
#print axioms CandidateConstraints.async_base_correspondence
#print axioms CandidateConstraints.async_ordering_correspondence
#print axioms Consistent.raw_async_ordering
end PTX.Model
