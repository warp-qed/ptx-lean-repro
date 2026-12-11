import Frontend.NativeAllocationRules
import Kernels.AmpereTiledMatmul.NativeCertificate

namespace AmpereTiledMatmul.NativeAllocation
open PTX.Model NativeMemory
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def fixedRegions (p : Params) : List Source.NativeAllocation :=
  [⟨.global p.launch.device, p.a, 2*p.elements .a, 0, 0⟩,
   ⟨.global p.launch.device, p.b, 2*p.elements .b, 1, 0⟩,
   ⟨.global p.launch.device, p.c, 4*p.elements .c, 2, 0⟩,
   ⟨.kernelParam p.launch.device p.launch.grid, 0, 40, 3, 0⟩]

def sharedOwner (p : Params) (block : Fin p.grid.toNat) : CTAId :=
  ⟨⟨p.launch.device, p.launch.grid, block.val⟩, block.val⟩

def sharedRegion (p : Params) (block : Fin p.grid.toNat) : Source.NativeAllocation :=
  ⟨.shared (sharedOwner p block), 0, 768*p.warps, 4+block.val, 0⟩

/-- Every actual launched CTA owns one full shared allocation, including all
of its warps' reused tiles. No single-CTA/grid-size restriction is added. -/
def sharedRegions (p : Params) : List Source.NativeAllocation :=
  (List.finRange p.grid.toNat).map (sharedRegion p)

def regions (p : Params) : List Source.NativeAllocation := fixedRegions p ++ sharedRegions p

theorem fixed_regions_valid (p : Params) (conditions : LayoutConditions p) :
    Source.nativeAllocationsValid (fixedRegions p) := by
  have hab := conditions.disjoint .a .b (by decide)
  have hac := conditions.disjoint .a .c (by decide)
  have hbc := conditions.disjoint .b .c (by decide)
  simp only [Params.pointer, Buffer.bytes] at hab hac hbc
  constructor
  · intro region member
    simp only [fixedRegions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer, Buffer.bytes] using conditions.noWrap .a
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer, Buffer.bytes] using conditions.noWrap .b
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer, Buffer.bytes] using conditions.noWrap .c
    · change 40 ≤ 2^64
      decide
  · intro left leftMember right rightMember
    simp only [fixedRegions, List.mem_cons, List.not_mem_nil, or_false] at leftMember rightMember
    rcases leftMember with rfl | rfl | rfl | rfl <;>
      rcases rightMember with rfl | rfl | rfl | rfl <;>
      simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps] <;> omega

theorem shared_regions_valid (p : Params) (warps : p.warps ≤ 32) :
    Source.nativeAllocationsValid (sharedRegions p) := by
  constructor
  · intro region member
    obtain ⟨block, _, rfl⟩ := List.mem_map.mp member
    change 0 + 768*p.warps ≤ 2^64
    omega
  · intro left leftMember right rightMember
    obtain ⟨first, _, rfl⟩ := List.mem_map.mp leftMember
    obtain ⟨last, _, rfl⟩ := List.mem_map.mp rightMember
    by_cases same : first = last
    · subst last
      exact Or.inr ⟨rfl, rfl⟩
    · left
      intro overlap
      have owner := MemorySpace.shared.inj overlap.1
      have index := congrArg CTAId.block owner
      exact same (Fin.ext index)

theorem regions_valid (p : Params) (conditions : LayoutConditions p) :
    Source.nativeAllocationsValid (regions p) := by
  have fixed := fixed_regions_valid p conditions
  have shared := shared_regions_valid p conditions.fullWarps.2
  constructor
  · intro region member
    rcases List.mem_append.mp member with member | member
    · exact fixed.1 region member
    · exact shared.1 region member
  · intro left leftMember right rightMember
    rcases List.mem_append.mp leftMember with leftMember | leftMember <;>
      rcases List.mem_append.mp rightMember with rightMember | rightMember
    · exact fixed.2 left leftMember right rightMember
    · obtain ⟨block, _, rfl⟩ := List.mem_map.mp rightMember
      simp only [fixedRegions, List.mem_cons, List.not_mem_nil, or_false] at leftMember
      rcases leftMember with rfl | rfl | rfl | rfl <;>
        simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps, sharedRegion]
    · obtain ⟨block, _, rfl⟩ := List.mem_map.mp leftMember
      simp only [fixedRegions, List.mem_cons, List.not_mem_nil, or_false] at rightMember
      rcases rightMember with rfl | rfl | rfl | rfl <;>
        simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps, sharedRegion]
    · exact shared.2 left leftMember right rightMember

private theorem layout_append (left right : List Source.NativeAllocation) (address : ByteAddress) :
    Source.nativeAllocationLayout (left ++ right) address =
      match Source.nativeAllocationLayout left address with
      | some physical => some physical
      | none => Source.nativeAllocationLayout right address := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
      by_cases hit : head.contains address <;>
        simp [Source.nativeAllocationLayout, hit, ih]

private theorem shared_list_none (p : Params) (blocks : List (Fin p.grid.toNat))
    (address : ByteAddress) (outside : ∀ owner, address.space ≠ .shared owner) :
    Source.nativeAllocationLayout (blocks.map (sharedRegion p)) address = none := by
  induction blocks with
  | nil => rfl
  | cons head tail ih =>
      have miss : ¬(sharedRegion p head).contains address := fun contained =>
        outside (sharedOwner p head) contained.1
      simp only [List.map_cons, Source.nativeAllocationLayout, ite_eq_right miss, ih]

theorem shared_layout_matches (p : Params) (warps : p.warps ≤ 32)
    (owner : CTAId) (offset : BitVec 64) :
    Source.nativeAllocationLayout (sharedRegions p) ⟨.shared owner, offset⟩ =
      if owner.cluster.device = p.launch.device ∧ owner.cluster.grid = p.launch.grid ∧
          owner.cluster.cluster = owner.block ∧ owner.block < p.grid.toNat ∧ offset.toNat < 768*p.warps
      then some ⟨4+owner.block, offset.toNat⟩ else none := by
  have table := shared_regions_valid p warps
  split
  · rename_i guard
    rcases guard with ⟨device, grid, cluster, block, byte⟩
    let selected : Fin p.grid.toNat := ⟨owner.block, block⟩
    have sameOwner : owner = sharedOwner p selected := by
      rcases owner with ⟨⟨d, g, c⟩, b⟩
      simp_all [sharedOwner, selected]
    apply (Source.nativeAllocationLayout_resolves_iff _ _ _ table).mpr
    refine ⟨sharedRegion p selected, List.mem_map.mpr ⟨selected, by simp, rfl⟩, ?_, ?_⟩
    · simpa [Source.NativeAllocation.contains, sharedRegion, sameOwner] using byte
    · simp [Source.NativeAllocation.physicalAt, sharedRegion, selected]
  · rename_i guard
    cases found : Source.nativeAllocationLayout (sharedRegions p) ⟨.shared owner, offset⟩ with
    | none => rfl
    | some physical =>
        obtain ⟨region, member, contained, _⟩ :=
          (Source.nativeAllocationLayout_resolves_iff _ _ _ table).mp found
        obtain ⟨selected, _, rfl⟩ := List.mem_map.mp member
        have sameOwner : owner = sharedOwner p selected := MemorySpace.shared.inj contained.1
        exfalso
        apply guard
        rw [sameOwner]
        exact ⟨rfl, rfl, rfl, selected.isLt, by
          simpa [Source.NativeAllocation.contains, sharedRegion] using contained.2.2⟩

theorem layout_matches (p : Params) (conditions : LayoutConditions p) :
    Source.nativeAllocationLayout (regions p) = (memory p).layout := by
  funext ⟨space, offset⟩
  rw [regions, layout_append]
  cases space with
  | shared owner =>
      simpa [fixedRegions, Source.nativeAllocationLayout, Source.NativeAllocation.contains, memory] using
        shared_layout_matches p conditions.fullWarps.2 owner offset
  | global device =>
      have empty := shared_list_none p (List.finRange p.grid.toNat) ⟨.global device, offset⟩ (by simp)
      by_cases same : device = p.launch.device <;>
        (try simp only [same] at empty) <;>
        simp [fixedRegions, Source.nativeAllocationLayout, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, sharedRegions, empty, memory, same] <;>
        split_ifs <;> rfl
  | kernelParam device grid =>
      have empty := shared_list_none p (List.finRange p.grid.toNat) ⟨.kernelParam device grid, offset⟩ (by simp)
      by_cases sameDevice : device = p.launch.device <;> by_cases sameGrid : grid = p.launch.grid <;>
        (try simp only [sameDevice, sameGrid] at empty) <;>
        simp [fixedRegions, Source.nativeAllocationLayout, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, sharedRegions, empty, memory, sameDevice, sameGrid] <;>
        split_ifs <;> rfl
  | constant device =>
      simpa [fixedRegions, Source.nativeAllocationLayout, Source.NativeAllocation.contains, memory, sharedRegions] using
        shared_list_none p (List.finRange p.grid.toNat) ⟨.constant device, offset⟩ (by simp)
  | «local» owner =>
      simpa [fixedRegions, Source.nativeAllocationLayout, Source.NativeAllocation.contains, memory, sharedRegions] using
        shared_list_none p (List.finRange p.grid.toNat) ⟨.local owner, offset⟩ (by simp)
  | functionParam owner frame =>
      simpa [fixedRegions, Source.nativeAllocationLayout, Source.NativeAllocation.contains, memory, sharedRegions] using
        shared_list_none p (List.finRange p.grid.toNat) ⟨.functionParam owner frame, offset⟩ (by simp)

def checkedMemory (p : Params) : Except String MemoryEnvironment :=
  Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters (regions p)

theorem checked_memory_matches (p : Params) (conditions : LayoutConditions p) :
    checkedMemory p = .ok (memory p) := by
  have table := regions_valid p conditions
  have fits : ∀ region ∈ regions p, region.fitsWidths (memory p).addressing.widths := by
    intro region member
    rcases List.mem_append.mp member with fixed | shared
    · have bound := (fixed_regions_valid p conditions).1 region fixed
      simp only [fixedRegions, List.mem_cons, List.not_mem_nil, or_false] at fixed
      rcases fixed with rfl | rfl | rfl | rfl <;>
        simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth,
          Source.NativeAllocation.withinAddressSpace, AddressWidth.bits, memory] using bound
    · obtain ⟨block, _, rfl⟩ := List.mem_map.mp shared
      change 0 + 768*p.warps ≤ 2^32
      have warps := conditions.fullWarps.2
      omega
  simp only [checkedMemory, Source.checkedNativeAllocationMemory,
    Source.checkedNativeAllocationLayout, ite_eq_left fits, ite_eq_left table,
    bind, Except.bind, pure, Except.pure]
  rw [layout_matches p conditions]

#print axioms fixed_regions_valid
#print axioms shared_regions_valid
#print axioms regions_valid
#print axioms shared_layout_matches
#print axioms layout_matches
#print axioms checked_memory_matches
end AmpereTiledMatmul.NativeAllocation
