import Common.Proof.Correspondence.ObservationFacetSpecification
import Tests.MemoryModel.OrderedMemoryPatterns

namespace PTX.Tests.ObservationPaths
open PTX.Model
open PTX.Tests.OrderedMemoryPatterns

def noOrder : Rel Nat := fun _ _=>False

def atomicMiddle (isReduction : Bool) : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread producer,if isReduction then .reduction else .atomic,
    ⟨.relaxed,some .gpu,.generic⟩,some (access false),some (access false)⟩

def chainOperations (isReduction : Bool) : List (MemoryOperation (BitVec 8)) :=
  [store .release .gpu .generic false,atomicMiddle isReduction,
   load consumer .acquire .gpu .generic false]

/-- A memory-relation fixture,not a new source Kernel or full Consistent
candidate. The RMW read/write share an operation identity. -/
def chain (isReduction : Bool) : ByteGraph (BitVec 8) :=
  ⟨layout,fun _=>0,fun id=>(chainOperations isReduction)[id]?,
    fun byte source read=>byte=⟨0,0⟩ ∧
      ((source=.event 0 ∧ read=1) ∨ (source=.event 1 ∧ read=2)),
    fun _ _ _=>False,none⟩

private theorem first_strong (isReduction : Bool) :
    (chain isReduction).strong noOrder 0 1 := by
  simp [ByteGraph.strong,chain,chainOperations,store,atomicMiddle,noOrder,
    MemoryOperation.morallyStrong,MemoryAttributes.effectiveScope,
    Scope.includesParticipant,Scope.includes,access,Footprint.completelyOverlap]

private theorem second_strong (isReduction : Bool) :
    (chain isReduction).strong noOrder 1 2 := by
  simp [ByteGraph.strong,chain,chainOperations,load,atomicMiddle,noOrder,
    MemoryOperation.morallyStrong,MemoryAttributes.effectiveScope,
    Scope.includesParticipant,Scope.includes,producer,consumer,ctaA,ctaB,
    access,Footprint.completelyOverlap]

private theorem middle_rmw (isReduction : Bool) : (chain isReduction).rmw 1 := by
  refine ⟨atomicMiddle isReduction,rfl,?_,access false,access false,rfl,rfl,
    rfl,rfl,rfl⟩
  cases isReduction <;> simp [atomicMiddle]

/-- Both atom and red may be internal atomic transfer nodes. Neither
coherence nor ordinary program order is used for these RF/RMW paths. -/
theorem atomic_chain_observed (isReduction : Bool) :
    (chain isReduction).Observation noOrder 0 2 := by
  exact .throughRMW
    (.direct (first_strong isReduction) ⟨⟨0,0⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩)
    (middle_rmw isReduction)
    (.direct (second_strong isReduction) ⟨⟨0,0⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩)

private theorem chain_rf_endpoints (isReduction : Bool) :
    ∀ byte source read,(chain isReduction).rf byte source read →
      (chain isReduction).readsByte read byte ∧
        (chain isReduction).sourceExists byte source := by
  intro byte source read chosen
  rcases chosen with ⟨rfl,first | second⟩
  · rcases first with ⟨rfl,rfl⟩
    exact ⟨⟨0,atomicMiddle isReduction,rfl,access false,rfl,
        ⟨.global 0,0⟩,rfl,rfl⟩,
      ⟨0,store .release .gpu .generic false,rfl,access false,rfl,
        ⟨.global 0,0⟩,rfl,rfl⟩⟩
  · rcases second with ⟨rfl,rfl⟩
    exact ⟨⟨0,load consumer .acquire .gpu .generic false,rfl,access false,rfl,
        ⟨.global 0,0⟩,rfl,rfl⟩,
      ⟨0,atomicMiddle isReduction,rfl,access false,rfl,
        ⟨.global 0,0⟩,rfl,rfl⟩⟩

theorem atomic_chain_has_typed_facet_path (isReduction : Bool) :
    (chain isReduction).FacetObservation noOrder 0 2 :=
  ((chain isReduction).observation_iff_facet_path noOrder
    (chain_rf_endpoints isReduction) 0 2).mp (atomic_chain_observed isReduction)

/-- This does not turn the reduction's internal arithmetic read into an
external READ/acquire anchor;that exclusion is independently checked in
OrderedMemoryPatterns.reduction_then_acquire_fence_is_not_acquire_pattern. -/
theorem reduction_internal_transfer_is_retained :
    (chain true).FacetObservation noOrder 0 2 :=
  atomic_chain_has_typed_facet_path true

def ordinaryOperations : List (MemoryOperation (BitVec 8)) :=
  [store .relaxed .gpu .generic false,
   load producer .relaxed .gpu .generic false,
   store .relaxed .gpu .generic false,
   load producer .relaxed .gpu .generic false]

def ordinary : ByteGraph (BitVec 8) :=
  ⟨layout,fun _=>0,fun id=>ordinaryOperations[id]?,
    fun byte source read=>byte=⟨0,0⟩ ∧
      ((source=.event 0 ∧ read=1) ∨ (source=.event 2 ∧ read=3)),
    fun _ _ _=>False,none⟩

private theorem ordinary_no_rmw : ∀ id,¬ordinary.rmw id := by
  rintro id ⟨operation,found,atomic⟩
  have member : operation∈ordinaryOperations := List.mem_of_getElem? found
  simp only [ordinaryOperations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals simp [MemoryOperation.isRMW,store,load] at atomic

theorem ordinary_rf_edges_and_intermediate_po :
    ordinary.Observation Nat.lt 0 1 ∧ ordinary.Observation Nat.lt 2 3 ∧
      Nat.lt 1 2 := by
  have first : ordinary.strong Nat.lt 0 1 := by
    simp [ByteGraph.strong,ordinary,ordinaryOperations,store,load,
      MemoryOperation.morallyStrong,access,Footprint.completelyOverlap]
  have last : ordinary.strong Nat.lt 2 3 := by
    simp [ByteGraph.strong,ordinary,ordinaryOperations,store,load,
      MemoryOperation.morallyStrong,access,Footprint.completelyOverlap]
  exact ⟨.direct first ⟨⟨0,0⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩,
    .direct last ⟨⟨0,0⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩,by change 1<2;decide⟩

/-- Two RF edges with a po-ordered load/store between them are not an
Observation chain:only one actual RMW may transfer between facets. -/
theorem ordinary_load_then_store_does_not_transfer :
    ¬ordinary.Observation Nat.lt 0 3 := by
  intro observed
  obtain ⟨_,byte,chosen⟩ :=
    (ordinary.observation_iff_direct_of_no_rmw Nat.lt ordinary_no_rmw 0 3).mp observed
  simp [ordinary] at chosen

/-- Each adjacent RF pair can be strong without the outer operations
being morally strong. Observation must not add transitivity of scopes. -/
def limitedScopeChain : ByteGraph (BitVec 8) :=
  {chain false with operation:=fun id=>
    if id=0 then some (store .release .cta .generic false)
    else (chain false).operation id}

theorem observation_does_not_imply_endpoint_moral_strength :
    limitedScopeChain.Observation noOrder 0 2 ∧
      ¬limitedScopeChain.strong noOrder 0 2 := by
  have first : limitedScopeChain.strong noOrder 0 1 := by
    simp [ByteGraph.strong,limitedScopeChain,chain,chainOperations,store,
      atomicMiddle,noOrder,MemoryOperation.morallyStrong,
      MemoryAttributes.effectiveScope,Scope.includesParticipant,Scope.includes,
      access,Footprint.completelyOverlap]
  have last : limitedScopeChain.strong noOrder 1 2 := second_strong false
  have middle : limitedScopeChain.rmw 1 := middle_rmw false
  constructor
  · exact .throughRMW
      (.direct first ⟨⟨0,0⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩) middle
      (.direct last ⟨⟨0,0⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩)
  · simp [ByteGraph.strong,limitedScopeChain,chain,chainOperations,store,load,
      noOrder,MemoryOperation.morallyStrong,MemoryAttributes.effectiveScope,
      Scope.includesParticipant,Scope.includes,producer,consumer,ctaA,ctaB]

#print axioms observation_does_not_imply_endpoint_moral_strength

#print axioms atomic_chain_observed
#print axioms atomic_chain_has_typed_facet_path
#print axioms reduction_internal_transfer_is_retained
#print axioms ordinary_rf_edges_and_intermediate_po
#print axioms ordinary_load_then_store_does_not_transfer
end PTX.Tests.ObservationPaths
