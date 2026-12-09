import Common.Proof.Correspondence.CausalityFacetSpecification
import Tests.MemoryModel.OrderedMemoryPatterns

namespace PTX.Tests.CausalCommunication
open PTX.Model
open PTX.Tests.OrderedMemoryPatterns

abbrev Byte := BitVec 8
def zero : PhysicalByte := ⟨0,0⟩
def cell (value : Byte) : MemoryAccess Byte :=
  ⟨⟨.global 0,0,4,by decide,by decide⟩,fun _=>value⟩
def ordinaryWrite (thread : ThreadId) (value : Byte) : MemoryOperation Byte :=
  ⟨.gpuThread thread,.store,⟨.relaxed,some .cta,.generic⟩,none,some (cell value)⟩
def red : MemoryOperation Byte :=
  ⟨.gpuThread producer,.reduction,⟨.relaxed,some .cta,.generic⟩,
    some (cell 0),some (cell 0)⟩

def present (operations : Nat → Option (MemoryOperation Byte)) (byte : PhysicalByte) :
    WriteSource → Prop
  | .initial=>True
  | .event id=>∃ value operation,operations id=some operation ∧ operation.writes layout byte value

def rankedCo (operations : Nat → Option (MemoryOperation Byte)) (rank : WriteSource → Nat)
    (byte : PhysicalByte) (first last : WriteSource) : Prop :=
  present operations byte first ∧ present operations byte last ∧ rank first < rank last

def graph (operations : Nat → Option (MemoryOperation Byte))
    (rf : PhysicalByte → WriteSource → Nat → Prop) (rank : WriteSource → Nat) : ByteGraph Byte :=
  ⟨layout,fun _=>0,operations,rf,rankedCo operations rank,none⟩

private theorem present_iff_source (operations : Nat → Option (MemoryOperation Byte))
    (rf : PhysicalByte → WriteSource → Nat → Prop) (rank : WriteSource → Nat)
    (byte : PhysicalByte) (source : WriteSource) :
    present operations byte source ↔ (graph operations rf rank).sourceExists byte source := by
  cases source with
  | initial=>
    constructor
    · intro _;exact ⟨0,rfl⟩
    · intro _;trivial
  | event id=>rfl

/-- A genuine partial per-bytecoherence order withtyped endpoints and
minimal initialization. Equal-rank actualwrites remain incomparable. -/
private theorem ranked_structure (operations : Nat → Option (MemoryOperation Byte))
    (rf : PhysicalByte → WriteSource → Nat → Prop) (rank : WriteSource → Nat)
    (initialRank : rank .initial=0) (positive : ∀ id,0<rank (.event id)) :
    (graph operations rf rank).CoherenceStructure := by
  refine ⟨?_,?_,?_,?_⟩
  · intro byte source ordered
    exact Nat.lt_irrefl _ ordered.2.2
  · intro byte first middle last left right
    exact ⟨left.1,right.2.1,Nat.lt_trans left.2.2 right.2.2⟩
  · intro byte first last ordered
    exact ⟨(present_iff_source operations rf rank byte first).mp ordered.1,
      (present_iff_source operations rf rank byte last).mp ordered.2.1⟩
  · intro byte write value written
    refine ⟨True.intro,?_,?_⟩
    · exact (present_iff_source operations rf rank byte (.event write)).mpr ⟨value,written⟩
    · rw [initialRank]
      exact positive write

def flatRank : WriteSource → Nat
  | .initial=>0
  | .event _=>1

def twoWrites : Nat → Option (MemoryOperation Byte) :=
  fun id=>[ordinaryWrite producer 0,ordinaryWrite consumer 1][id]?

def emptyRF : PhysicalByte → WriteSource → Nat → Prop := fun _ _ _=>False
def incomparableWrites : ByteGraph Byte := graph twoWrites emptyRF flatRank
def forward : PhysicalByte → Rel Nat := fun byte first last=>byte=zero ∧ first=0 ∧ last=1

theorem excluding_reverse_communication_does_not_supply_causal_coherence :
    incomparableWrites.CoherenceStructure ∧
      incomparableWrites.FacetCausalCompatibility forward ∧
      ¬incomparableWrites.CoherenceAxiom forward := by
  refine ⟨ranked_structure twoWrites emptyRF flatRank rfl (fun _=>by simp [flatRank]),?_,?_⟩
  · intro byte first last communication backwards
    cases communication with
    | readsFrom write read _ _ chosen=>cases chosen
    | coherence first last _ _ ordered=>
      have bad : (1:Nat)<1:=ordered.2.2
      exact Nat.lt_irrefl _ bad
    | fromRead read write source _ _ _ chosen _=>cases chosen
  · intro coherence
    have first : incomparableWrites.writes 0 zero 0 :=
      ⟨ordinaryWrite producer 0,rfl,cell 0,rfl,⟨.global 0,0⟩,rfl,rfl⟩
    have last : incomparableWrites.writes 1 zero 1 :=
      ⟨ordinaryWrite consumer 1,rfl,cell 1,rfl,⟨.global 0,0⟩,rfl,rfl⟩
    have ordered:=coherence 0 1 zero 0 1 first last ⟨rfl,rfl,rfl⟩
    exact Nat.lt_irrefl 1 ordered.2.2

def redOperations : Nat → Option (MemoryOperation Byte) :=
  fun id=>[red,ordinaryWrite consumer 1][id]?
def redRF : PhysicalByte → WriteSource → Nat → Prop :=
  fun byte source read=>byte=zero ∧ source=.initial ∧ read=0
def redRank : WriteSource → Nat
  | .initial=>0
  | .event id=>if id=0 then 2 else 1
def redGraph : ByteGraph Byte := graph redOperations redRF redRank
def backward : PhysicalByte → Rel Nat := fun byte first last=>byte=zero ∧ first=1 ∧ last=0

private theorem red_read : redGraph.readsByte 0 zero :=
  ⟨0,red,rfl,cell 0,rfl,⟨.global 0,0⟩,rfl,rfl⟩
private theorem red_write : redGraph.writes 0 zero 0 :=
  ⟨red,rfl,cell 0,rfl,⟨.global 0,0⟩,rfl,rfl⟩
private theorem other_write : redGraph.writes 1 zero 1 :=
  ⟨ordinaryWrite consumer 1,rfl,cell 1,rfl,⟨.global 0,0⟩,rfl,rfl⟩

private theorem initial_before_other : redGraph.co zero .initial (.event 1) :=
  ⟨True.intro,⟨1,ordinaryWrite consumer 1,rfl,cell 1,rfl,⟨.global 0,0⟩,rfl,rfl⟩,by decide⟩

/-- The current/reference-facet causality clause is not guarded by moral
strength. This is a relation-level fixture,not an alleged hardware outcome
or a complete candidate satisfying the opposite weaker interpretation. -/
theorem red_internal_causality_is_not_guarded_by_moral_strength :
    redGraph.CoherenceStructure ∧ redGraph.CoherenceAxiom backward ∧
      ¬redGraph.strong (fun _ _=>False) 0 1 ∧
      ¬redGraph.CausalityWriteBeforeRead backward ∧
      ¬redGraph.FacetCausalCompatibility backward := by
  refine ⟨ranked_structure redOperations redRF redRank rfl ?_,?_,?_,?_,?_⟩
  · intro id;by_cases same:id=0 <;> simp [redRank,same]
  · intro first last byte firstValue lastValue firstWrite lastWrite ordered
    rcases ordered with ⟨rfl,rfl,rfl⟩
    exact ⟨(present_iff_source redOperations redRF redRank zero (.event 1)).mpr
        ⟨firstValue,firstWrite⟩,
      (present_iff_source redOperations redRF redRank zero (.event 0)).mpr
        ⟨lastValue,lastWrite⟩,by decide⟩
  · simp [ByteGraph.strong,redGraph,graph,redOperations,red,ordinaryWrite,
      MemoryOperation.morallyStrong,MemoryAttributes.effectiveScope,
      Scope.includesParticipant,Scope.includes,producer,consumer,ctaA,ctaB]
  · intro law
    exact law 1 0 zero .initial 1 other_write red_read
      ⟨rfl,rfl,rfl⟩ initial_before_other ⟨rfl,rfl,rfl⟩
  · intro compatible
    exact compatible zero ⟨0,.read⟩ ⟨1,.write⟩
      (.fromRead 0 1 .initial red_read ⟨1,other_write⟩ ⟨0,rfl⟩
        ⟨rfl,rfl,rfl⟩ initial_before_other) ⟨rfl,rfl,rfl⟩

/-- InternalFR is a real facetedge butis hidden atoperation level. Itdoes
not contradict cause here:there isno reverse self-cause. Otherred RF/FR
edges,including the non-diagonal one above,are not erased. -/
theorem internal_fr_projection_retains_causal_boundary :
    redGraph.ByteFacetCommunication zero ⟨0,.read⟩ ⟨0,.write⟩ ∧
      ¬redGraph.OperationByteCommunication zero 0 0 ∧ ¬backward zero 0 0 := by
  refine ⟨.fromRead 0 0 .initial red_read ⟨0,red_write⟩ ⟨0,rfl⟩
    ⟨rfl,rfl,rfl⟩ ?_,?_,?_⟩
  · exact ⟨True.intro,⟨0,red,rfl,cell 0,rfl,⟨.global 0,0⟩,rfl,rfl⟩,by decide⟩
  · simp [ByteGraph.OperationByteCommunication,redGraph,graph,redRF,rankedCo,redRank]
  · simp [backward]

#print axioms excluding_reverse_communication_does_not_supply_causal_coherence
#print axioms red_internal_causality_is_not_guarded_by_moral_strength
#print axioms internal_fr_projection_retains_causal_boundary
end PTX.Tests.CausalCommunication
