import Frontend.NativeAllocationRules
import Kernels.HopperMatmulParam.Proof

namespace HopperMatmulParam.NativeAllocation
open PTX.Model
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def sharedOwner (p : Params) : CTAId := ⟨⟨p.launch.device, p.launch.grid, 0⟩, 0⟩

/-- A/B/C, the global parameter alias, its actual kernel-parameter view,
and the single CTA's shared allocation. Both parameter views name the same
logical allocation3. This table does not encode opaque tensor-map bytes. -/
def regions (p : Params) : List Source.NativeAllocation :=
  [⟨.global p.launch.device, p.a, p.byteLength .a, 0, 0⟩,
   ⟨.global p.launch.device, p.b, p.byteLength .b, 1, 0⟩,
   ⟨.global p.launch.device, p.c, p.byteLength .c, 2, 0⟩,
   ⟨.global p.launch.device, p.parameterWindow.base, p.parameterWindow.size, 3, 0⟩,
   ⟨.kernelParam p.launch.device p.launch.grid, 0, p.parameterWindow.size, 3, 0⟩,
   ⟨.shared (sharedOwner p), 0, 4624, 6, 0⟩]

theorem regions_valid (p : Params) (image : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p image a b) :
    Source.nativeAllocationsValid (regions p) := by
  have hab := pre.disjoint .a .b (by decide)
  have hac := pre.disjoint .a .c (by decide)
  have had := pre.disjoint .a .arguments (by decide)
  have hbc := pre.disjoint .b .c (by decide)
  have hbd := pre.disjoint .b .arguments (by decide)
  have hcd := pre.disjoint .c .arguments (by decide)
  simp only [Params.pointer, Params.byteLength] at hab hac had hbc hbd hcd
  constructor
  · intro region member
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using pre.noWrap .a
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using pre.noWrap .b
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using pre.noWrap .c
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer, Params.byteLength] using pre.noWrap .arguments
    · have range := pre.noWrap .arguments
      change p.parameterWindow.base.toNat + p.parameterWindow.size ≤ 2^64 at range
      change 0 + p.parameterWindow.size ≤ 2^64
      omega
    · change 4624 ≤ 2^64
      decide
  · intro left leftMember right rightMember
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at leftMember rightMember
    rcases leftMember with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases rightMember with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps, Params.byteLength] <;> omega

theorem layout_matches (p : Params) (image : InitialMemory) :
    Source.nativeAllocationLayout (regions p) = (memory p image).layout := by
  funext ⟨space, offset⟩
  cases space with
  | global device =>
      by_cases same : device = p.launch.device <;>
        simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, memory, Params.byteLength, AddressWindow.contains, same]
  | kernelParam device grid =>
      by_cases sameDevice : device = p.launch.device <;>
        by_cases sameGrid : grid = p.launch.grid <;>
        simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, memory, sameDevice, sameGrid]
  | shared owner =>
      rcases owner with ⟨⟨device, grid, cluster⟩, block⟩
      simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains,
        Source.NativeAllocation.physicalAt, sharedOwner, memory, and_assoc]
  | constant device => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | «local» owner => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | functionParam owner frame => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]

def checkedMemory (p : Params) (image : InitialMemory) : Except String MemoryEnvironment :=
  Source.checkedNativeAllocationMemory (memory p image).addressing (memory p image).entryParameters (regions p)

theorem checked_memory_matches (p : Params) (image : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p image a b) :
    checkedMemory p image = .ok (memory p image) := by
  have table := regions_valid p image a b pre
  have fits : ∀ region ∈ regions p, region.fitsWidths (memory p image).addressing.widths := by
    intro region member
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth, memory,
        AddressWidths.forSpace, AddressWidth.bits, Params.pointer] using pre.noWrap .a
    · simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth, memory,
        AddressWidths.forSpace, AddressWidth.bits, Params.pointer] using pre.noWrap .b
    · simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth, memory,
        AddressWidths.forSpace, AddressWidth.bits, Params.pointer] using pre.noWrap .c
    · simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth, memory,
        AddressWidths.forSpace, AddressWidth.bits, Params.pointer, Params.byteLength] using pre.noWrap .arguments
    · have range := pre.noWrap .arguments
      change p.parameterWindow.base.toNat + p.parameterWindow.size ≤ 2^64 at range
      change 0 + p.parameterWindow.size ≤ 2^64
      omega
    · change 4624 ≤ 2^32
      decide
  simp only [checkedMemory, Source.checkedNativeAllocationMemory,
    Source.checkedNativeAllocationLayout, ite_eq_left fits, ite_eq_left table,
    bind, Except.bind, pure, Except.pure]
  rw [layout_matches]

/-- Actual PTX source entry with checked allocation views and the existing
typed parameter image. Opaque host descriptor encoding is a separate gap. -/
def decode (p : Params) (profile : MachineProfile) (image : InitialMemory) : Source.M KernelLaunch := do
  let allocatedMemory ← checkedMemory p image
  Source.decodeSourceLaunch Kernels.HopperMatmulParam.Source.module parameterSymbols {}
    (geometry p) profile allocatedMemory image

theorem source_launch (p : Params) (profile : MachineProfile) (image : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p image a b) :
    decode p profile image = .ok (kernel p profile image) := by
  simpa only [decode, checked_memory_matches p image a b pre, bind, Except.bind] using
    source_launch_decoded p profile image

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile) (image : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p image a b) :
    ∃ launched : KernelLaunch, decode p profile image = .ok launched ∧ Pre p launched.initial a b ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete → Post p a b e.observe) ∧
      (∃ e : ObservedExecution launched, Consistent e ∧ e.execution.Complete) := by
  exact ⟨kernel p profile image, source_launch p profile image a b pre, pre,
    HopperMatmulParam.correctness_and_nonvacuity p profile image a b pre⟩

theorem pre_satisfiable (profile : MachineProfile)
    (a : Matrix 64 (inner demoParams)) (b : Matrix (inner demoParams) 8) :
    ∃ image launched, decode demoParams profile image = .ok launched ∧ Pre demoParams launched.initial a b := by
  obtain ⟨image, pre⟩ := HopperMatmulParam.pre_satisfiable a b
  exact ⟨image, kernel demoParams profile image, source_launch demoParams profile image a b pre, pre⟩

#print axioms regions_valid
#print axioms layout_matches
#print axioms checked_memory_matches
#print axioms source_launch
#print axioms correctness_and_nonvacuity
#print axioms pre_satisfiable
end
end HopperMatmulParam.NativeAllocation
