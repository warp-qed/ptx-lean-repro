import Common.PTX.MemoryModel.Protocols.TmaCompletion
import Common.PTX.MemoryModel.Protocols.CopyOrdering
import Common.PTX.MemoryModel.Protocols.CopyMBarrierProtocol

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

/-- Integrated copy/mbarrier ordering component, not the full WGMMA/TMA
consistency predicate. Only actual copy DATA gets issue/completion BC edges;
implicit asynchronous mbarrier control never receives those edges. -/
def copyAwareOrder (g : ExecutionGraph Byte) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) (x y : Nat) : Prop :=
  g.ordinarySW barriers x y ∨
  g.copyAwareAcquireReleaseSW mbarriers x y ∨
  g.mbarrierPhaseSW mbarriers x y ∨
  g.asyncIssueOrder x y ∨
  g.copyReadWriteOrder x y ∨
  g.groupCompletionOrder x y

def copyAwareBaseCausality (g : ExecutionGraph Byte) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) : Rel Nat :=
  Rel.TC (Rel.union g.po (g.copyAwareOrder barriers mbarriers))

/-- Completion visibility is a nontransitive byte/proxy relation. Inserting
it into the BC closure would incorrectly compose an issue's ordinary
predecessors with an implicit complete-tx or arrive-on publication. -/
def copyAwareProxyPreserved (g : ExecutionGraph Byte) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) (b : PhysicalByte) (x y : Nat) : Prop :=
  let base := g.copyAwareBaseCausality barriers mbarriers
  g.proxyPreservedBaseFor base b x y ∨
  g.bulkCompletionCause mbarriers base b x y ∨
  g.bulkGroupCompletionCause base b x y ∨
  g.copyMBarrierCause mbarriers base b x y ∨
  g.tmaDescriptorCompletionCause mbarriers base b x y

def copyAwareCause (g : ExecutionGraph Byte) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) (b : PhysicalByte) (x y : Nat) : Prop :=
  g.copyAwareProxyPreserved barriers mbarriers b x y ∨
  ∃ z, g.toByteGraph.Observation g.po x z ∧
    g.copyAwareProxyPreserved barriers mbarriers b z y

theorem po_into_copy_aware_base (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    {x y : Nat} (h : g.po x y) :
    g.copyAwareBaseCausality barriers mbarriers x y :=
  Rel.TC.edge (Or.inl h)

theorem copy_aware_base_transitive (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    Rel.Transitive (g.copyAwareBaseCausality barriers mbarriers) := by
  intro x y z hxy hyz
  exact Rel.tc_trans hxy hyz

theorem bulk_publication_into_copy_aware_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (b : PhysicalByte) (x y : Nat)
    (h : g.bulkCompletionCause mbarriers
      (g.copyAwareBaseCausality barriers mbarriers) b x y) :
    g.copyAwareCause barriers mbarriers b x y :=
  Or.inl (Or.inr (Or.inl h))

theorem copy_mbarrier_publication_into_copy_aware_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (b : PhysicalByte) (x y : Nat)
    (h : g.copyMBarrierCause mbarriers
      (g.copyAwareBaseCausality barriers mbarriers) b x y) :
    g.copyAwareCause barriers mbarriers b x y :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem tma_descriptor_into_copy_aware_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (read destination : Nat)
    (h : g.tmaDescriptorCompletionCause mbarriers
      (g.copyAwareBaseCausality barriers mbarriers) byte read destination) :
    g.copyAwareCause barriers mbarriers byte read destination :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem ordinary_base_subset_copy_aware_base (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    Rel.Subset (g.ordinaryBaseCausality barriers)
      (g.copyAwareBaseCausality barriers mbarriers) := by
  intro x y h
  apply Rel.tc_mono (s := Rel.union g.po (g.copyAwareOrder barriers mbarriers)) ?_ h
  intro a b hedge
  rcases hedge with hpo | hsw
  · exact Or.inl hpo
  · exact Or.inr (Or.inl hsw)

theorem copy_base_subset_copy_aware_base (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    Rel.Subset (g.copyBaseCausality barriers)
      (g.copyAwareBaseCausality barriers mbarriers) := by
  intro x y h
  apply Rel.tc_mono (s := Rel.union g.po (g.copyAwareOrder barriers mbarriers)) ?_ h
  intro a b hedge
  rcases hedge with hpo | hsw | hcopy
  · exact Or.inl hpo
  · exact Or.inr (Or.inl hsw)
  · rcases hcopy with hi | hrw | hwait
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrw)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hwait.1)))))

theorem cause_for_base_into_copy_aware_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (base : Rel Nat) (hb : Rel.Subset base (g.copyAwareBaseCausality barriers mbarriers))
    {b : PhysicalByte} {x y : Nat} (h : g.causeForBase base b x y) :
    g.copyAwareCause barriers mbarriers b x y := by
  have hlarger := g.causeForBase_mono hb h
  rcases hlarger with hp | ⟨z, ho, hp⟩
  · exact Or.inl (Or.inl hp)
  · exact Or.inr ⟨z, ho, Or.inl hp⟩

theorem ordinary_cause_subset_copy_aware_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (b : PhysicalByte) :
    Rel.Subset (g.ordinaryCause barriers b) (g.copyAwareCause barriers mbarriers b) := by
  intro x y h
  change g.causeForBase (g.ordinaryBaseCausality barriers) b x y at h
  exact g.cause_for_base_into_copy_aware_cause barriers mbarriers
    (g.ordinaryBaseCausality barriers)
    (g.ordinary_base_subset_copy_aware_base barriers mbarriers) h

theorem copy_cause_subset_copy_aware_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (b : PhysicalByte) :
    Rel.Subset (g.copyCause barriers b) (g.copyAwareCause barriers mbarriers b) := by
  intro x y h
  exact g.cause_for_base_into_copy_aware_cause barriers mbarriers
    (g.copyBaseCausality barriers)
    (g.copy_base_subset_copy_aware_base barriers mbarriers) h

end ExecutionGraph
end PTX.Model
