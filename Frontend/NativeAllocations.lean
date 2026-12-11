import Common.PTX.Semantics.Memory

namespace PTX.Model.Source
set_option autoImplicit false

/-- A finite virtual view of an allocation supplied by the host. Allocation
identity is logical metadata, not a claimed CUDA physical-address encoding.
Zero-length views describe no bytes; aliases may share identity and offsets. -/
structure NativeAllocation where
  space : MemorySpace
  base : BitVec 64
  size : Nat
  allocation : Nat
  allocationOffset : Nat := 0
  deriving DecidableEq, Repr

namespace NativeAllocation

def contains (region : NativeAllocation) (address : ByteAddress) : Prop :=
  address.space = region.space ∧ region.base.toNat ≤ address.offset.toNat ∧
    address.offset.toNat < region.base.toNat + region.size

instance (region : NativeAllocation) (address : ByteAddress) : Decidable (region.contains address) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def withinAddressSpace (region : NativeAllocation) : Prop :=
  region.base.toNat + region.size ≤ 2^64

instance (region : NativeAllocation) : Decidable region.withinAddressSpace :=
  inferInstanceAs (Decidable (_ ≤ _))

def addressWidth (widths : AddressWidths) : MemorySpace → AddressWidth
  | .global _ => widths.globalWidth
  | .constant _ => widths.constantWidth
  | .shared _ => widths.sharedWidth
  | .local _ => widths.localWidth
  | .kernelParam .. | .functionParam .. => widths.paramWidth

def fitsWidths (region : NativeAllocation) (widths : AddressWidths) : Prop :=
  region.base.toNat + region.size ≤ 2^(addressWidth widths region.space).bits

instance (region : NativeAllocation) (widths : AddressWidths) : Decidable (region.fitsWidths widths) :=
  inferInstanceAs (Decidable (_ ≤ _))

def physicalAt (region : NativeAllocation) (address : ByteAddress) : PhysicalByte :=
  ⟨region.allocation, region.allocationOffset + (address.offset.toNat - region.base.toNat)⟩

/-- Empty views do not overlap; numeric overlap in different state spaces
also does not create an alias or a conflicting mapping. -/
def overlaps (left right : NativeAllocation) : Prop :=
  left.space = right.space ∧ 0 < left.size ∧ 0 < right.size ∧
    left.base.toNat < right.base.toNat + right.size ∧
    right.base.toNat < left.base.toNat + left.size

def compatible (left right : NativeAllocation) : Prop :=
  ¬ left.overlaps right ∨
    (left.allocation = right.allocation ∧
      left.allocationOffset + right.base.toNat = right.allocationOffset + left.base.toNat)

instance (left right : NativeAllocation) : Decidable (left.overlaps right) := by
  unfold overlaps
  infer_instance

instance (left right : NativeAllocation) : Decidable (left.compatible right) := by
  unfold compatible
  infer_instance

end NativeAllocation

/-- Validate ranges and all shared virtual bytes before choosing a lookup
order. Consistent overlapping views and distinct virtual aliases are allowed. -/
def nativeAllocationsValid (regions : List NativeAllocation) : Prop :=
  (∀ region ∈ regions, region.withinAddressSpace) ∧
    ∀ left ∈ regions, ∀ right ∈ regions, left.compatible right

instance (regions : List NativeAllocation) : Decidable (nativeAllocationsValid regions) := by
  unfold nativeAllocationsValid
  infer_instance

def nativeAllocationLayout : List NativeAllocation → Layout
  | [], _ => none
  | region :: rest, address =>
      if region.contains address then some (region.physicalAt address)
      else nativeAllocationLayout rest address

def checkedNativeAllocationLayout (regions : List NativeAllocation) : Except String Layout :=
  if nativeAllocationsValid regions then .ok (nativeAllocationLayout regions)
  else .error "native allocation table wraps an address space or gives conflicting physical mappings"

/-- Reuse the existing interpreter environment. Address windows and immutable
entry bytes remain supplied explicitly; no Oracle or output is synthesized. -/
def checkedNativeAllocationMemory (addressing : AddressModel) (parameters : EntryParameterImage)
    (regions : List NativeAllocation) : Except String MemoryEnvironment :=
  if ∀ region ∈ regions, region.fitsWidths addressing.widths then do
    let layout ← checkedNativeAllocationLayout regions
    pure ⟨addressing, layout, parameters⟩
  else .error "native allocation exceeds its configured state-space address width"

end PTX.Model.Source
