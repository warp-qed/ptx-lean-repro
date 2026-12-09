import Common.PTX.MemoryModel.Relations.Relations

namespace PTX.Model

structure LaunchId where
  device : Nat
  grid : Nat
  deriving DecidableEq, Repr

structure ClusterId where
  device : Nat
  grid : Nat
  cluster : Nat
  deriving DecidableEq, Repr

structure CTAId where
  cluster : ClusterId
  block : Nat
  deriving DecidableEq, Repr

structure ThreadId where
  cta : CTAId
  warp : Nat
  lane : Fin 32
  deriving DecidableEq, Repr

def ThreadId.launch (t : ThreadId) : LaunchId :=
  ⟨t.cta.cluster.device, t.cta.cluster.grid⟩

/-- Distinct storage namespaces. Equal numeric addresses do not identify
shared/local storage belonging to different owners. -/
inductive MemorySpace where
  | global (device : Nat)
  | constant (device : Nat)
  | shared (owner : CTAId)
  | local (owner : ThreadId)
  | kernelParam (device grid : Nat)
  | functionParam (owner : ThreadId) (frame : Nat)
  deriving DecidableEq, Repr

structure ByteAddress where
  space : MemorySpace
  offset : BitVec 64
  deriving DecidableEq, Repr

/-- Allocation identity permits distinct virtual addresses to alias the same byte.
Physical identity is separate from virtual-address/proxy ordering conditions. -/
structure PhysicalByte where
  allocation : Nat
  offset : Nat
  deriving DecidableEq, Repr

abbrev Layout := ByteAddress → Option PhysicalByte
/-- Two event contexts may resolve the same or distinct virtual addresses
to one common physical byte. Neither context is substituted for the other. -/
def AliasesBetween (left right : Layout) (x y : ByteAddress) : Prop :=
  ∃ b,left x=some b ∧ right y=some b

def Aliases (layout : Layout) (x y : ByteAddress) : Prop :=
  ∃ b, layout x = some b ∧ layout y = some b

/-- A nonempty contiguous access, without address-space wraparound.
Malformed or out-of-allocation accesses are not silently repaired. -/
structure Footprint where
  space : MemorySpace
  base : BitVec 64
  size : Nat
  positive : 0 < size
  noWrap : base.toNat + size ≤ 2^64

namespace Footprint
def contains (f : Footprint) (a : ByteAddress) : Prop :=
  a.space = f.space ∧ f.base.toNat ≤ a.offset.toNat ∧
    a.offset.toNat < f.base.toNat + f.size

instance (f : Footprint) (a : ByteAddress) : Decidable (f.contains a) := by
  unfold contains
  infer_instance

def byteAt (f : Footprint) (i : Fin f.size) : ByteAddress :=
  ⟨f.space, BitVec.ofNat 64 (f.base.toNat + i.val)⟩

def overlap (f g : Footprint) : Prop := ∃ a, f.contains a ∧ g.contains a
def completelyOverlap (f g : Footprint) : Prop :=
  f.space = g.space ∧ f.base = g.base ∧ f.size = g.size

def allocated (layout : Layout) (f : Footprint) : Prop :=
  ∀ a, f.contains a → ∃ b, layout a = some b

theorem at_toNat (f : Footprint) (i : Fin f.size) :
    (f.byteAt i).offset.toNat = f.base.toNat + i.val := by
  have hi := i.isLt
  have hb := f.noWrap
  have h : f.base.toNat + i.val < 2^64 := by omega
  exact Nat.mod_eq_of_lt h

theorem at_mem (f : Footprint) (i : Fin f.size) : f.contains (f.byteAt i) := by
  change f.space = f.space ∧
    f.base.toNat ≤ (f.byteAt i).offset.toNat ∧
    (f.byteAt i).offset.toNat < f.base.toNat + f.size
  rw [at_toNat]
  exact ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩

theorem overlap_symm {f g : Footprint} (h : f.overlap g) : g.overlap f := by
  obtain ⟨a, hf, hg⟩ := h
  exact ⟨a, hg, hf⟩

end Footprint
end PTX.Model

namespace PTX.Model.Footprint

/-- Equal-size naturally aligned accesses that overlap virtually cover
the same complete interval. This says nothing about distinct virtual aliases. -/
theorem aligned_overlap_complete (f g : Footprint) (hsize : f.size=g.size)
    (hf : f.base.toNat % f.size=0) (hg : g.base.toNat % g.size=0)
    (overlap : f.overlap g) : f.completelyOverlap g := by
  obtain ⟨byte,hfb,hgb⟩ := overlap
  have hfm : (f.base.toNat/f.size)*f.size=f.base.toNat := by
    rw [Nat.div_mul_self_eq_mod_sub_self,hf,Nat.sub_zero]
  have hgm : (g.base.toNat/g.size)*g.size=g.base.toNat := by
    rw [Nat.div_mul_self_eq_mod_sub_self,hg,Nat.sub_zero]
  have hfd : byte.offset.toNat/f.size=f.base.toNat/f.size := by
    apply (Nat.div_eq_iff f.positive).mpr
    rw [hfm]
    exact ⟨hfb.2.1,by have hb := hfb.2.2; have hp := f.positive; omega⟩
  have hgd : byte.offset.toNat/g.size=g.base.toNat/g.size := by
    apply (Nat.div_eq_iff g.positive).mpr
    rw [hgm]
    exact ⟨hgb.2.1,by have hb := hgb.2.2; have hp := g.positive; omega⟩
  have hquot : f.base.toNat/f.size=g.base.toNat/g.size :=
    hfd.symm.trans (by simpa [hsize] using hgd)
  refine ⟨hfb.1.symm.trans hgb.1,BitVec.eq_of_toNat_eq ?_,hsize⟩
  calc
    f.base.toNat = (f.base.toNat/f.size)*f.size := hfm.symm
    _ = (g.base.toNat/g.size)*g.size := by rw [hquot,hsize]
    _ = g.base.toNat := hgm

#print axioms aligned_overlap_complete
end PTX.Model.Footprint
