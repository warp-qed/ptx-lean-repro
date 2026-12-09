import Common.PTX.MemoryModel.Axioms.MemoryAxioms
import Common.Proof.Execution.Memory.MemoryAccessRules

namespace PTX.Model.Tests.StoreBuffering
open PTX.Model
set_option maxHeartbeats 1000000

/-- A byte-level conformance test of the common memory axioms. It is not
a source-to-Complete kernel certificate. The two thread histories are
W(x,1);R(y,0) and W(y,1);R(x,0), without a synchronizing fence. -/
def physical (cell : Fin 2) : PhysicalByte := ⟨0,cell.val⟩
def access (cell : Fin 2) (value : BitVec 8) : MemoryAccess (BitVec 8) :=
  ⟨⟨.global 0,BitVec.ofNat 64 cell.val,1,by decide,by
      have h:=cell.isLt
      simp only [BitVec.toNat_ofNat]
      omega⟩,fun _=>value⟩

def layout (address : ByteAddress) : Option PhysicalByte :=
  if address.space=.global 0 ∧ address.offset.toNat<2 then
    some ⟨0,address.offset.toNat⟩ else none

theorem access_at_physical (cell : Fin 2) (stored value : BitVec 8) (byte : PhysicalByte) :
    (access cell stored).atPhysical layout byte value ↔
      byte=physical cell ∧ value=stored := by
  rw [MemoryAccess.atPhysical_iff_index]
  let zero : Fin (access cell stored).footprint.size := ⟨0,by change 0<1; decide⟩
  constructor
  · rintro ⟨i,hl,hv⟩
    have hi : i=zero := by
      apply Fin.ext
      have bound := i.isLt
      change i.val<1 at bound
      change i.val=0
      omega
    subst i
    have expected : layout ((access cell stored).footprint.byteAt zero)=some (physical cell) := by
      fin_cases cell <;> rfl
    have hb := Option.some.inj (expected.symm.trans hl)
    exact ⟨hb.symm,hv.symm⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨zero,?_,rfl⟩
    fin_cases cell <;> rfl

def thread (block : Nat) : ThreadId := ⟨⟨⟨0,0,0⟩,block⟩,0,0⟩
def attributes : MemoryAttributes := ⟨.relaxed,some .gpu,.generic⟩
def store (block : Nat) (cell : Fin 2) : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread (thread block),.store,attributes,none,some (access cell 1)⟩
def load (block : Nat) (cell : Fin 2) : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread (thread block),.load,attributes,some (access cell 0),none⟩

def operation (id : Nat) : Option (MemoryOperation (BitVec 8)) :=
  if id=0 then some (store 0 0)
  else if id=1 then some (load 0 1)
  else if id=2 then some (store 1 1)
  else if id=3 then some (load 1 0)
  else none

def po (x y : Nat) : Prop := (x=0 ∧ y=1) ∨ (x=2 ∧ y=3)
def cause (_ : PhysicalByte) (_ _ : Nat) : Prop := False
def graph : ByteGraph (BitVec 8) :=
  ⟨layout,fun _=>0,operation,
    fun byte source read=>
      source=.initial ∧
        ((read=1 ∧ byte=physical 1) ∨ (read=3 ∧ byte=physical 0)),
    fun byte first second=>
      first=.initial ∧
        ((byte=physical 0 ∧ second=.event 0) ∨
         (byte=physical 1 ∧ second=.event 2)),none⟩

theorem active_operation (id : Nat) (op : MemoryOperation (BitVec 8))
    (h : graph.operation id=some op) : id=0 ∨ id=1 ∨ id=2 ∨ id=3 := by
  by_contra outside
  have h0 : id≠0 := by tauto
  have h1 : id≠1 := by tauto
  have h2 : id≠2 := by tauto
  have h3 : id≠3 := by tauto
  simp [graph,operation,h0,h1,h2,h3] at h

theorem reads_iff (id : Nat) (byte : PhysicalByte) (value : BitVec 8) :
    graph.reads id byte value ↔
      ((id=1 ∧ byte=physical 1) ∨ (id=3 ∧ byte=physical 0)) ∧ value=0 := by
  by_cases h0 : id=0
  · subst id; simp [ByteGraph.reads,graph,operation,MemoryOperation.reads,store,load,access_at_physical]
  · by_cases h1 : id=1
    · subst id; simp [ByteGraph.reads,graph,operation,MemoryOperation.reads,store,load,access_at_physical]
    · by_cases h2 : id=2
      · subst id; simp [ByteGraph.reads,graph,operation,MemoryOperation.reads,store,load,access_at_physical]
      · by_cases h3 : id=3
        · subst id; simp [ByteGraph.reads,graph,operation,MemoryOperation.reads,store,load,access_at_physical]
        · simp [ByteGraph.reads,graph,operation,h0,h1,h2,h3]

theorem writes_iff (id : Nat) (byte : PhysicalByte) (value : BitVec 8) :
    graph.writes id byte value ↔
      ((id=0 ∧ byte=physical 0) ∨ (id=2 ∧ byte=physical 1)) ∧ value=1 := by
  by_cases h0 : id=0
  · subst id; simp [ByteGraph.writes,graph,operation,MemoryOperation.writes,store,load,access_at_physical]
  · by_cases h1 : id=1
    · subst id; simp [ByteGraph.writes,graph,operation,MemoryOperation.writes,store,load,access_at_physical]
    · by_cases h2 : id=2
      · subst id; simp [ByteGraph.writes,graph,operation,MemoryOperation.writes,store,load,access_at_physical]
      · by_cases h3 : id=3
        · subst id; simp [ByteGraph.writes,graph,operation,MemoryOperation.writes,store,load,access_at_physical]
        · simp [ByteGraph.writes,graph,operation,h0,h1,h2,h3]

theorem unique_write_per_byte (byte : PhysicalByte) (x y : Nat) (v w : BitVec 8)
    (hx : graph.writes x byte v) (hy : graph.writes y byte w) : x=y := by
  rw [writes_iff] at hx hy
  rcases hx.1 with ⟨rfl,hb⟩ | ⟨rfl,hb⟩ <;>
    rcases hy.1 with ⟨rfl,hc⟩ | ⟨rfl,hc⟩ <;>
    simp_all [physical]

theorem po_not_strong (x y : Nat) (ordered : po x y) : ¬graph.strong po x y := by
  rcases ordered with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [ByteGraph.strong,graph,operation,MemoryOperation.morallyStrong,
      store,load,access,Footprint.completelyOverlap]

def communicationRank (id : Nat) : Nat := if id=0 ∨ id=2 then 1 else 0

theorem communication_increases_rank (x y : Nat) (h : graph.communication x y) :
    communicationRank x<communicationRank y := by
  obtain ⟨byte,hr | hc | ⟨_,hf⟩⟩ := h
  · simp [graph] at hr
  · simp [graph] at hc
  · obtain ⟨source,hs,hc⟩ := hf
    change source=.initial ∧ _ at hs
    rcases hs with ⟨rfl,⟨rfl,hb⟩ | ⟨rfl,hb⟩⟩ <;>
      rcases hc.2 with ⟨hb2,he⟩ | ⟨hb2,he⟩
    all_goals simp_all [physical,communicationRank]

theorem sc_per_location : graph.SCPerLocation po := by
  intro slice pairwise id path
  have increasing : Rel.Subset
      (Rel.restrict (Rel.union po (Rel.inter (graph.strong po) graph.communication)) slice)
      (fun x y=>communicationRank x<communicationRank y) := by
    intro x y edge
    obtain ⟨hx,hpo | ⟨_,hc⟩,hy⟩ := edge
    · have distinct : x≠y := by
        rcases hpo with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      exact False.elim (po_not_strong x y hpo (pairwise x y hx hy distinct))
    · exact communication_increases_rank x y hc
  have cycle := Rel.tc_mono increasing path
  have same : communicationRank id<communicationRank id :=
    Rel.tc_of_transitive (r:=fun x y : Nat=>communicationRank x<communicationRank y)
      (by intro a b c first second; exact Nat.lt_trans first second) cycle
  exact Nat.lt_irrefl _ same

theorem operation_properties (id : Nat) (op : MemoryOperation (BitVec 8))
    (h : graph.operation id=some op) :
    op.wellFormed ∧ ∀ a, (op.read=some a ∨ op.write=some a) →
      a.footprint.size=1 ∧ a.footprint.base.toNat % 1=0 := by
  rcases active_operation id op h with rfl | rfl | rfl | rfl
  all_goals simp only [graph,operation,ite_true,ite_false,reduceCtorEq] at h
  all_goals cases h
  all_goals simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed,attributes,store,load,access]

theorem no_mixed_size_race : graph.noMixedSizeRace po cause := by
  intro x y raced
  obtain ⟨byte,conflict,_,_,_⟩ := raced
  obtain ⟨m,n,a,b,hx,hy,ha,hb,overlap⟩ := conflict.2.1
  apply ByteGraph.uniformSize_of_aligned_overlap graph x y m n 1 hx hy
    (operation_properties x m hx).1 (operation_properties y n hy).1
    (operation_properties x m hx).2 (operation_properties y n hy).2
  exact conflict.2.1

theorem enabled_memory_laws : graph.EnabledMemoryLaws po cause := by
  constructor
  · intro r byte hr _
    obtain ⟨value,hvalue⟩ := hr
    obtain ⟨hread,_⟩ := (reads_iff r byte value).mp hvalue
    refine ⟨.initial,⟨0,rfl⟩,⟨rfl,hread⟩,?_⟩
    intro source hsource
    exact hsource.1
  · intro r byte source value hr _ hs
    have valueZero := ((reads_iff r byte value).mp hr).2
    have sourceInitial : source=.initial := hs.1
    subst source
    exact valueZero.symm
  · constructor
    · intro byte source h
      cases source <;> simp [graph] at h
    · constructor
      · intro byte a b c hab hbc
        have hb : b=.initial := hbc.1
        subst b
        simp [graph] at hab
      · constructor
        · intro byte first second h
          rcases h with ⟨rfl,⟨hb,rfl⟩ | ⟨hb,rfl⟩⟩
          all_goals refine ⟨⟨0,rfl⟩,⟨1,?_⟩⟩
          all_goals apply (writes_iff _ _ _).mpr
          · exact ⟨Or.inl ⟨rfl,hb⟩,rfl⟩
          · exact ⟨Or.inr ⟨rfl,hb⟩,rfl⟩
        · intro byte id value hw
          obtain ⟨⟨rfl,hb⟩ | ⟨rfl,hb⟩,_⟩ := (writes_iff id byte value).mp hw
          · exact ⟨rfl,Or.inl ⟨hb,rfl⟩⟩
          · exact ⟨rfl,Or.inr ⟨hb,rfl⟩⟩
  · intro byte x y vx vy distinct hx hy _
    exact False.elim (distinct (unique_write_per_byte byte x y vx vy hx hy))
  · intro byte x y _
    constructor <;> intro h <;> exact WriteSource.noConfusion h.1
  · intro x y byte v w _ _ impossible
    exact False.elim impossible
  · intro r w byte other source _ _ _ impossible
    exact False.elim (WriteSource.noConfusion impossible.1)
  · intro a w byte other source ha
    obtain ⟨op,hop,hrmw⟩ := ha
    rcases active_operation a op hop with rfl | rfl | rfl | rfl
    all_goals simp only [graph,operation,ite_true,ite_false,reduceCtorEq] at hop
    all_goals cases hop
    all_goals simp [MemoryOperation.isRMW,store,load] at hrmw
  · exact sc_per_location
  · intro r w byte _ _ impossible
    exact False.elim impossible
  · intro w r byte source value _ _ impossible
    exact False.elim impossible

/-- The common memory constraints allow both loads to obtain initialization. -/
theorem relaxed_store_buffering_allowed :
    graph.noMixedSizeRace po cause ∧ graph.MemoryAxioms po cause ∧
      graph.rf (physical 1) .initial 1 ∧ graph.rf (physical 0) .initial 3 :=
  ⟨no_mixed_size_race,fun _=>enabled_memory_laws,⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,
    ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩⟩

/-- In contrast, the combined all-location relation has the SB cycle.
SC-per-location must not silently become global sequential consistency. -/
theorem all_location_communication_and_po_has_cycle :
    ¬Rel.Acyclic (Rel.union po graph.communication) := by
  intro acyclic
  have edge01 : Rel.union po graph.communication 0 1 := Or.inl (Or.inl ⟨rfl,rfl⟩)
  have edge12 : Rel.union po graph.communication 1 2 := by
    refine Or.inr ⟨physical 1,Or.inr (Or.inr ⟨by decide,.initial,?_,?_⟩)⟩
    · exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
  have edge23 : Rel.union po graph.communication 2 3 := Or.inl (Or.inr ⟨rfl,rfl⟩)
  have edge30 : Rel.union po graph.communication 3 0 := by
    refine Or.inr ⟨physical 0,Or.inr (Or.inr ⟨by decide,.initial,?_,?_⟩)⟩
    · exact ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
    · exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
  exact acyclic 0 (Rel.TC.tail (Rel.TC.tail (Rel.TC.tail (Rel.TC.edge edge01) edge12) edge23) edge30)

#print axioms relaxed_store_buffering_allowed
#print axioms all_location_communication_and_po_has_cycle
end PTX.Model.Tests.StoreBuffering
