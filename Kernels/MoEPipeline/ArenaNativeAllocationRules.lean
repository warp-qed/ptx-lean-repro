import Frontend.NativeAllocationRules
import Kernels.MoEPipeline.Arena

namespace MoEPipeline
open PTX.Model

/-- The MoE arena is shared only by this pipeline's three kernels. Its
nine allocation views therefore stay here, outside the general Common model. -/
def Arena.nativeRegion (arena : Arena) (buffer : Buffer) : Source.NativeAllocation :=
  ⟨.global arena.device, arena.pointer buffer, arena.byteLength buffer, allocation buffer, 0⟩

def Arena.nativeRegions (arena : Arena) : List Source.NativeAllocation :=
  (List.finRange 9).map arena.nativeRegion

theorem Arena.native_regions_valid (arena : Arena) (valid : arena.Valid) :
    Source.nativeAllocationsValid arena.nativeRegions := by
  constructor
  · intro region member
    obtain ⟨buffer, _, rfl⟩ := List.mem_map.mp member
    exact valid.noWrap buffer
  · intro left leftMember right rightMember
    obtain ⟨first, _, rfl⟩ := List.mem_map.mp leftMember
    obtain ⟨last, _, rfl⟩ := List.mem_map.mp rightMember
    by_cases same : first = last
    · subst last
      exact Or.inr ⟨rfl, rfl⟩
    · left
      have disjoint := valid.disjoint first last same
      simp only [Source.NativeAllocation.overlaps, Arena.nativeRegion] at *
      rintro ⟨_, _, _, before, after⟩
      omega

private theorem layout_map_buffers (arena : Arena) (buffers : List Buffer) (address : ByteAddress) :
    Source.nativeAllocationLayout (buffers.map arena.nativeRegion) address =
      match address.space with
      | .global device =>
          if device = arena.device then buffers.findSome? (arena.lookupBuffer address.offset.toNat)
          else none
      | _ => none := by
  induction buffers with
  | nil => cases address.space <;> simp [Source.nativeAllocationLayout]
  | cons head tail ih =>
      cases space : address.space with
      | global device =>
          by_cases same : device = arena.device <;>
            simp [Source.nativeAllocationLayout, Arena.nativeRegion, Source.NativeAllocation.contains,
              Source.NativeAllocation.physicalAt, Arena.lookupBuffer, List.findSome?_cons, space, same, ih];
            split <;> rfl
      | kernelParam device grid | constant device | shared owner | «local» owner | functionParam owner frame =>
          simp [Source.nativeAllocationLayout, Arena.nativeRegion, Source.NativeAllocation.contains, space, ih]

theorem Arena.native_layout_matches (arena : Arena) :
    Source.nativeAllocationLayout arena.nativeRegions = arena.globalLayout := by
  funext address
  have actual := layout_map_buffers arena (List.finRange 9) address
  cases space : address.space <;>
    simpa [Arena.nativeRegions, Arena.globalLayout, Arena.locate, space] using actual

/-- Parameter storage has its original per-launch private identity3. It is
not another persistent arena buffer or an initialized device output. -/
def Arena.nativeLaunchRegions (arena : Arena) (launch : LaunchId) (parameterSize : Nat) :
    List Source.NativeAllocation :=
  ⟨.kernelParam launch.device launch.grid, 0, parameterSize, 3, 0⟩ :: arena.nativeRegions

theorem Arena.native_launch_regions_valid (arena : Arena) (valid : arena.Valid)
    (launch : LaunchId) (parameterSize : Nat) (bound : parameterSize ≤ 2^64) :
    Source.nativeAllocationsValid (arena.nativeLaunchRegions launch parameterSize) := by
  have globals := arena.native_regions_valid valid
  constructor
  · intro region member
    rcases List.mem_cons.mp member with rfl | member
    · simpa [Source.NativeAllocation.withinAddressSpace] using bound
    · exact globals.1 region member
  · intro left leftMember right rightMember
    rcases List.mem_cons.mp leftMember with rfl | leftMember <;>
      rcases List.mem_cons.mp rightMember with rfl | rightMember
    · exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨buffer, _, rfl⟩ := List.mem_map.mp rightMember
      simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps, Arena.nativeRegion]
    · obtain ⟨buffer, _, rfl⟩ := List.mem_map.mp leftMember
      simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps, Arena.nativeRegion]
    · exact globals.2 left leftMember right rightMember

theorem Arena.native_launch_layout_matches (arena : Arena) (launch : LaunchId) (parameterSize : Nat) :
    Source.nativeAllocationLayout (arena.nativeLaunchRegions launch parameterSize) =
      fun address => match address.space with
      | .kernelParam device grid =>
          if device = launch.device ∧ grid = launch.grid ∧ address.offset.toNat < parameterSize
          then some ⟨3, address.offset.toNat⟩ else none
      | _ => arena.globalLayout address := by
  funext address
  rw [Arena.nativeLaunchRegions, Source.nativeAllocationLayout, arena.native_layout_matches]
  cases space : address.space <;>
    simp [Source.NativeAllocation.contains, Source.NativeAllocation.physicalAt, Arena.globalLayout, space, and_assoc]

def Arena.checkedNativeMemory (arena : Arena) (launch : LaunchId) (parameterSize : Nat)
    (parameters : EntryParameterImage) : Except String MemoryEnvironment :=
  Source.checkedNativeAllocationMemory
    ⟨⟨.b64, .b64, .b64, .b64, .b64, .b64⟩, []⟩ parameters
    (arena.nativeLaunchRegions launch parameterSize)

theorem Arena.checked_native_memory_matches (arena : Arena) (valid : arena.Valid)
    (launch : LaunchId) (parameterSize : Nat) (bound : parameterSize ≤ 2^64)
    (parameters : EntryParameterImage) :
    arena.checkedNativeMemory launch parameterSize parameters =
      .ok ⟨⟨⟨.b64, .b64, .b64, .b64, .b64, .b64⟩, []⟩,
        Source.nativeAllocationLayout (arena.nativeLaunchRegions launch parameterSize), parameters⟩ := by
  have table := arena.native_launch_regions_valid valid launch parameterSize bound
  have fits : ∀ region ∈ arena.nativeLaunchRegions launch parameterSize,
      region.fitsWidths ⟨.b64, .b64, .b64, .b64, .b64, .b64⟩ := by
    intro region member
    have within := table.1 region member
    cases space : region.space <;>
      simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth,
        Source.NativeAllocation.withinAddressSpace, AddressWidths.forSpace, AddressWidth.bits, space] using within
  simp only [Arena.checkedNativeMemory, Source.checkedNativeAllocationMemory, ite_eq_left fits,
    Source.checkedNativeAllocationLayout, ite_eq_left table, bind, Except.bind, pure, Except.pure]

#print axioms Arena.native_regions_valid
#print axioms Arena.native_layout_matches
#print axioms Arena.native_launch_regions_valid
#print axioms Arena.native_launch_layout_matches
#print axioms Arena.checked_native_memory_matches
end MoEPipeline
