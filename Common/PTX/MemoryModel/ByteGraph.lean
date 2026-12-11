import Common.PTX.Base.Scope

namespace PTX.Model
universe u

/-- Payload is indexed by each accessed byte, never by a whole-cell address.
The byte type is parametric to accommodate the paper's symbolic real fragments. -/
structure MemoryAccess (Byte : Type u) where
  footprint : Footprint
  payload : Fin footprint.size → Byte

namespace MemoryAccess
variable {Byte : Type u}
def atAddress (m : MemoryAccess Byte) (a : ByteAddress) : Option Byte :=
  if h : m.footprint.contains a then
    some (m.payload ⟨a.offset.toNat - m.footprint.base.toNat, by
      have h0 := h.2.1
      have h1 := h.2.2
      omega⟩)
  else none

def atPhysical (m : MemoryAccess Byte) (layout : Layout)
    (b : PhysicalByte) (v : Byte) : Prop :=
  ∃ a, m.atAddress a = some v ∧ layout a = some b

theorem atAddress_byteAt (m : MemoryAccess Byte) (i : Fin m.footprint.size) :
    m.atAddress (m.footprint.byteAt i) = some (m.payload i) := by
  unfold atAddress
  rw [dite_eq_left (m.footprint.at_mem i)]
  congr 2
  apply Fin.ext
  simp only [m.footprint.at_toNat]
  omega
end MemoryAccess

inductive MemoryOperationKind where
  | load | store | atomic | reduction
  /-- PTX9.4 §9.7.10.29: a weak update of the entire opaque128B object.
  Read/write facets do not imply an atomic RMW. -/
  | tensorMapReplace
  deriving DecidableEq, Repr

/-- Read and write facets belong to the same operation for an RMW.
Nonmemory events and their ordering are assembled separately. -/
structure MemoryOperation (Byte : Type u) where
  issuer : Participant
  kind : MemoryOperationKind
  attributes : MemoryAttributes
  read : Option (MemoryAccess Byte)
  write : Option (MemoryAccess Byte)

namespace MemoryOperation
variable {Byte : Type u}
def reads (m : MemoryOperation Byte) (layout : Layout) (b : PhysicalByte) (v : Byte) : Prop :=
  ∃ access, m.read = some access ∧ access.atPhysical layout b v
def writes (m : MemoryOperation Byte) (layout : Layout) (b : PhysicalByte) (v : Byte) : Prop :=
  ∃ access, m.write = some access ∧ access.atPhysical layout b v

def isRMW (m : MemoryOperation Byte) : Prop :=
  (m.kind = .atomic ∨ m.kind = .reduction) ∧ ∃ r w, m.read = some r ∧ m.write = some w ∧
    r.footprint.completelyOverlap w.footprint

/-- Shape and semantic qualifiers of ordinary memory operations.
Address-space/instruction legality is checked by the interpreter separately. -/
def wellFormed (m : MemoryOperation Byte) : Prop :=
  m.attributes.wellFormed ∧
  match m.kind with
  | .load => (∃ r, m.read = some r) ∧ m.write = none ∧
      m.attributes.semantics ≠ .release ∧ m.attributes.semantics ≠ .acqRel
  | .store => m.read = none ∧ (∃ w, m.write = some w) ∧
      m.attributes.semantics ≠ .acquire ∧ m.attributes.semantics ≠ .acqRel
  | .atomic => m.isRMW ∧ m.attributes.semantics ≠ .weak ∧
      m.attributes.semantics ≠ .volatile
  | .reduction => m.isRMW ∧
      (m.attributes.semantics = .relaxed ∨ m.attributes.semantics = .release)
  | .tensorMapReplace => m.attributes.semantics = .weak ∧
      m.attributes.proxy = .generic ∧
      ∃ r w, m.read = some r ∧ m.write = some w ∧
        r.footprint.completelyOverlap w.footprint ∧ r.footprint.size = 128

def morallyStrong (po : Rel Nat) (x y : Nat)
    (m n : MemoryOperation Byte) : Prop :=
  (po x y ∨ po y x ∨
    ∃ sx sy, m.attributes.effectiveScope = some sx ∧
      n.attributes.effectiveScope = some sy ∧
      sx.includesParticipant m.issuer n.issuer ∧ sy.includesParticipant n.issuer m.issuer) ∧
  m.attributes.proxy = n.attributes.proxy ∧
  ∀ a b, (m.read = some a ∨ m.write = some a) →
    (n.read = some b ∨ n.write = some b) →
    a.footprint.completelyOverlap b.footprint
end MemoryOperation

inductive WriteSource where
  | initial
  | event (id : Nat)
  deriving DecidableEq, Repr

/-- Relations are indexed by physical byte. This is a memory-graph component,
not an implementation of the complete execution/consistency predicate. -/
structure ByteGraph (Byte : Type u) where
  layout : Layout
  initial : PhysicalByte → Byte
  operation : Nat → Option (MemoryOperation Byte)
  rf : PhysicalByte → WriteSource → Nat → Prop
  co : PhysicalByte → WriteSource → WriteSource → Prop
  /-- None is the original fixed-layout single-launch graph. A shared history
  supplies the actual launch layout for each global event identity. -/
  eventLayouts : Option (Nat → Layout) := none

namespace ByteGraph
variable {Byte : Type u}

@[simp] def layoutAt (g : ByteGraph Byte) (id : Nat) : Layout :=
  match g.eventLayouts with
  | none=>g.layout
  | some contexts=>contexts id

theorem layoutAt_of_fixed (g : ByteGraph Byte) (fixed : g.eventLayouts=none) (id : Nat) :
    g.layoutAt id=g.layout := by
  simp only [layoutAt,fixed]

def reads (g : ByteGraph Byte) (id : Nat) (b : PhysicalByte) (v : Byte) : Prop :=
  ∃ op, g.operation id = some op ∧ op.reads (g.layoutAt id) b v
def writes (g : ByteGraph Byte) (id : Nat) (b : PhysicalByte) (v : Byte) : Prop :=
  ∃ op, g.operation id = some op ∧ op.writes (g.layoutAt id) b v
def sourceValue (g : ByteGraph Byte) (b : PhysicalByte) : WriteSource → Byte → Prop
  | .initial, v => g.initial b = v
  | .event id, v => g.writes id b v

def sourceExists (g : ByteGraph Byte) (b : PhysicalByte) (s : WriteSource) : Prop :=
  ∃ v, g.sourceValue b s v
def readsByte (g : ByteGraph Byte) (id : Nat) (b : PhysicalByte) : Prop :=
  ∃ v, g.reads id b v

def strong (g : ByteGraph Byte) (po : Rel Nat) (x y : Nat) : Prop :=
  ∃ a b, g.operation x = some a ∧ g.operation y = some b ∧
    a.morallyStrong po x y b

def rmw (g : ByteGraph Byte) (id : Nat) : Prop :=
  ∃ op, g.operation id = some op ∧ op.isRMW

/-- From-read on one byte: the selected source is coherence-before the write. -/
def fr (g : ByteGraph Byte) (b : PhysicalByte) (r w : Nat) : Prop :=
  ∃ s, g.rf b s r ∧ g.co b s (.event w)

/-- PTX §8.2.1 defines operation overlap using virtual address ranges.
Physical aliasing remains a separate relation used by rf/co and alias fences. -/
def virtualOverlap (g : ByteGraph Byte) (x y : Nat) : Prop :=
  ∃ m n a b, g.operation x = some m ∧ g.operation y = some n ∧
    (m.read = some a ∨ m.write = some a) ∧
    (n.read = some b ∨ n.write = some b) ∧ a.footprint.overlap b.footprint

def conflictAt (g : ByteGraph Byte) (b : PhysicalByte) (x y : Nat) : Prop :=
  x ≠ y ∧ g.virtualOverlap x y ∧
    (((∃ v, g.writes x b v) ∧
      ((∃ v, g.reads y b v) ∨ (∃ v, g.writes y b v))) ∨
    ((∃ v, g.reads x b v) ∧ (∃ v, g.writes y b v)))

def conflict (g : ByteGraph Byte) (x y : Nat) : Prop :=
  ∃ b, g.conflictAt b x y

/-- Race detection remains separate from its applicability consequences. -/
def raceAt (g : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (b : PhysicalByte) (x y : Nat) : Prop :=
  g.conflictAt b x y ∧ ¬ cause b x y ∧ ¬ cause b y x ∧ ¬ g.strong po x y

def dataRace (g : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (x y : Nat) : Prop :=
  ∃ b, g.raceAt po cause b x y

def uniformSize (g : ByteGraph Byte) (x y : Nat) : Prop :=
  ∀ a b m n, g.operation x = some a → g.operation y = some b →
    (a.read = some m ∨ a.write = some m) →
    (b.read = some n ∨ b.write = some n) →
    m.footprint.completelyOverlap n.footprint

def noMixedSizeRace (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ x y, g.dataRace po cause x y → g.uniformSize x y

/-- The uniform-size read/write and write/write cases both taint reads.
This predicate is separate from the no-mixed-size-race applicability condition. -/
def tainted (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat) (r : Nat) (b : PhysicalByte) : Prop :=
  (∃ w v, g.writes w b v ∧ g.dataRace po cause r w ∧ g.uniformSize r w) ∨
  (∃ w z v u, g.writes w b v ∧ g.writes z b u ∧
    g.dataRace po cause w z ∧ g.uniformSize w z)

end ByteGraph
end PTX.Model

namespace PTX.Model.MemoryOperation

theorem wellFormed_read_write_interval {Byte : Type} (m : MemoryOperation Byte)
    (h : m.wellFormed) (readAccess writeAccess : MemoryAccess Byte)
    (hr : m.read=some readAccess) (hw : m.write=some writeAccess) :
    readAccess.footprint.completelyOverlap writeAccess.footprint := by
  cases hk : m.kind with
  | load =>
    simp only [wellFormed,hk] at h
    obtain ⟨_,_,hn,_⟩ := h
    rw [hn] at hw
    cases hw
  | store =>
    simp only [wellFormed,hk] at h
    obtain ⟨_,hn,_⟩ := h
    rw [hn] at hr
    cases hr
  | atomic | reduction =>
    simp only [wellFormed,hk,isRMW] at h
    obtain ⟨_,⟨_,r,w,hrr,hww,hov⟩,_⟩ := h
    have her := Option.some.inj (hrr.symm.trans hr)
    have hew := Option.some.inj (hww.symm.trans hw)
    subst readAccess
    subst writeAccess
    exact hov
  | tensorMapReplace =>
    simp only [wellFormed,hk] at h
    obtain ⟨_,_,_,r,w,hrr,hww,hov,_⟩ := h
    have her := Option.some.inj (hrr.symm.trans hr)
    have hew := Option.some.inj (hww.symm.trans hw)
    subst readAccess
    subst writeAccess
    exact hov

theorem wellFormed_same_interval {Byte : Type} (m : MemoryOperation Byte)
    (h : m.wellFormed) (a b : MemoryAccess Byte)
    (ha : m.read=some a ∨ m.write=some a)
    (hb : m.read=some b ∨ m.write=some b) :
    a.footprint.completelyOverlap b.footprint := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have he := Option.some.inj (ha.symm.trans hb)
    subst b
    exact ⟨rfl,rfl,rfl⟩
  · exact wellFormed_read_write_interval m h a b ha hb
  · have hv := wellFormed_read_write_interval m h b a hb ha
    exact ⟨hv.1.symm,hv.2.1.symm,hv.2.2.symm⟩
  · have he := Option.some.inj (ha.symm.trans hb)
    subst b
    exact ⟨rfl,rfl,rfl⟩

end PTX.Model.MemoryOperation

namespace PTX.Model.ByteGraph

theorem uniformSize_of_aligned_overlap {Byte : Type} (g : ByteGraph Byte)
    (x y : Nat) (m n : MemoryOperation Byte) (width : Nat)
    (hx : g.operation x=some m) (hy : g.operation y=some n)
    (hm : m.wellFormed) (hn : n.wellFormed)
    (hmShape : ∀ access, (m.read=some access ∨ m.write=some access) →
      access.footprint.size=width ∧ access.footprint.base.toNat % width=0)
    (hnShape : ∀ access, (n.read=some access ∨ n.write=some access) →
      access.footprint.size=width ∧ access.footprint.base.toNat % width=0)
    (hov : g.virtualOverlap x y) : g.uniformSize x y := by
  obtain ⟨mx,ny,a0,b0,hxm,hyn,ha0,hb0,hov⟩ := hov
  have hem := Option.some.inj (hx.symm.trans hxm)
  have hen := Option.some.inj (hy.symm.trans hyn)
  subst mx
  subst ny
  have hma := hmShape a0 ha0
  have hnb := hnShape b0 hb0
  have hmiddle := Footprint.aligned_overlap_complete a0.footprint b0.footprint
    (hma.1.trans hnb.1.symm) (by simpa [hma.1] using hma.2) (by simpa [hnb.1] using hnb.2) hov
  intro opx opy a b hopx hopy ha hb
  have he := Option.some.inj (hx.symm.trans hopx)
  subst opx
  have he := Option.some.inj (hy.symm.trans hopy)
  subst opy
  have hleft := MemoryOperation.wellFormed_same_interval m hm a a0 ha ha0
  have hright := MemoryOperation.wellFormed_same_interval n hn b0 b hb0 hb
  exact ⟨hleft.1.trans (hmiddle.1.trans hright.1),
    hleft.2.1.trans (hmiddle.2.1.trans hright.2.1),
    hleft.2.2.trans (hmiddle.2.2.trans hright.2.2)⟩

#print axioms uniformSize_of_aligned_overlap
end PTX.Model.ByteGraph

namespace PTX.Model.ByteGraph
universe uReadOnly

theorem readonly_no_race_of_incoming_causes {Byte : Type uReadOnly} (g : ByteGraph Byte)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat) (read : Nat)
    (readonly : ∀ byte value,¬g.writes read byte value)
    (incoming : ∀ byte readValue,g.reads read byte readValue →
      ∀ write written,g.writes write byte written → cause byte write read) :
    ∀ other,¬g.dataRace po cause read other ∧ ¬g.dataRace po cause other read := by
  intro other
  constructor
  · rintro ⟨byte,hconflict,hforward,hbackward,_⟩
    rcases hconflict.2.2 with ⟨⟨written,hw⟩,_⟩ | ⟨⟨value,hr⟩,⟨written,hw⟩⟩
    · exact readonly byte written hw
    · exact hbackward (incoming byte value hr other written hw)
  · rintro ⟨byte,hconflict,hforward,hbackward,_⟩
    rcases hconflict.2.2 with ⟨⟨written,hw⟩,(⟨value,hr⟩ | ⟨value,hr⟩)⟩ | ⟨_,⟨written,hw⟩⟩
    · exact hforward (incoming byte value hr other written hw)
    · exact readonly byte value hr
    · exact readonly byte written hw

theorem readonly_no_race_of_unwritten_reads {Byte : Type uReadOnly} (g : ByteGraph Byte)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat) (read : Nat)
    (readonly : ∀ byte value,¬g.writes read byte value)
    (unwritten : ∀ byte readValue,g.reads read byte readValue →
      ∀ write written,¬g.writes write byte written) :
    ∀ other,¬g.dataRace po cause read other ∧ ¬g.dataRace po cause other read :=
  readonly_no_race_of_incoming_causes g po cause read readonly
    (fun byte value hr write written hw => False.elim (unwritten byte value hr write written hw))

#print axioms readonly_no_race_of_incoming_causes
end PTX.Model.ByteGraph
