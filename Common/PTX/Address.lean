import Common.PTX.Relations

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
