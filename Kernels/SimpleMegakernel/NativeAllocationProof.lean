import Frontend.NativeAllocationRules
import Kernels.SimpleMegakernel.NativeMemoryProof

namespace SimpleMegakernel.Unified.NativeAllocation
open PTX.Model
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Host allocation views for the counter, two outputs and actual parameter
storage. Addresses are the arbitrary original parameters; no result is stored
in this metadata. Logical allocation IDs match this Kernel's existing layout. -/
def regions (p : Params) : List Source.NativeAllocation :=
  [⟨.global 0, BitVec.ofNat 64 p.counter, 4, 0, 0⟩,
   ⟨.global 0, BitVec.ofNat 64 p.x, 4, 1, 0⟩,
   ⟨.global 0, BitVec.ofNat 64 p.y, 4, 2, 0⟩,
   ⟨.kernelParam 0 0, 0, 24, 3, 0⟩]

theorem pointer_toNat (p : Params) (noWrap : ∀ buffer, p.base buffer + 4 ≤ 2^64)
    (buffer : Cell) : (BitVec.ofNat 64 (p.base buffer)).toNat = p.base buffer := by
  change p.base buffer % 2^64 = p.base buffer
  apply Nat.mod_eq_of_lt
  have bound := noWrap buffer
  omega

theorem regions_valid (p : Params)
    (noWrap : ∀ buffer, p.base buffer + 4 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 4 ≤ p.base last ∨ p.base last + 4 ≤ p.base first) :
    Source.nativeAllocationsValid (regions p) := by
  have ha := pointer_toNat p noWrap .counter
  have hb := pointer_toNat p noWrap .x
  have hc := pointer_toNat p noWrap .y
  simp only [Params.base] at ha hb hc
  have hab := disjoint .counter .x (by decide)
  have hac := disjoint .counter .y (by decide)
  have hbc := disjoint .x .y (by decide)
  simp only [Params.base] at hab hac hbc
  constructor
  · intro region member
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · simpa [Source.NativeAllocation.withinAddressSpace, ha, Params.base] using noWrap .counter
    · simpa [Source.NativeAllocation.withinAddressSpace, hb, Params.base] using noWrap .x
    · simpa [Source.NativeAllocation.withinAddressSpace, hc, Params.base] using noWrap .y
    · decide
  · intro left leftMember right rightMember
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at leftMember rightMember
    rcases leftMember with rfl | rfl | rfl | rfl <;>
      rcases rightMember with rfl | rfl | rfl | rfl <;>
      simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps, ha, hb, hc] <;>
      omega

theorem layout_matches (p : Params) (noWrap : ∀ buffer, p.base buffer + 4 ≤ 2^64) :
    Source.nativeAllocationLayout (regions p) = (memory p).layout := by
  have ha := pointer_toNat p noWrap .counter
  have hb := pointer_toNat p noWrap .x
  have hc := pointer_toNat p noWrap .y
  simp only [Params.base] at ha hb hc
  funext ⟨space, offset⟩
  cases space with
  | global device =>
      cases device <;>
        simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, memory, ha, hb, hc]
  | kernelParam device grid =>
      cases device <;> cases grid <;>
        simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, memory, ha, hb, hc]
  | constant device => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | shared owner => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | «local» owner => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | functionParam owner frame => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]

/-- Only the address-window and immutable ABI image are reused. The layout
argument is constructed and checked from the allocation views above. -/
def checkedMemory (p : Params) : Except String MemoryEnvironment :=
  Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters (regions p)

theorem checked_memory_matches (p : Params)
    (noWrap : ∀ buffer, p.base buffer + 4 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 4 ≤ p.base last ∨ p.base last + 4 ≤ p.base first) :
    checkedMemory p = .ok (memory p) := by
  have valid := regions_valid p noWrap disjoint
  have same := layout_matches p noWrap
  have fits : ∀ region ∈ regions p, region.fitsWidths (memory p).addressing.widths := by
    intro region member
    have bound := valid.1 region member
    cases space : region.space <;>
      simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth,
        Source.NativeAllocation.withinAddressSpace, AddressWidth.bits, memory, space] using bound
  simp only [checkedMemory, Source.checkedNativeAllocationMemory,
    Source.checkedNativeAllocationLayout, ite_eq_left fits, ite_eq_left valid,
    bind, Except.bind, pure, Except.pure]
  rw [same]

def decode (p : Params) (profile : MachineProfile) (other : InitialMemory) :
    Source.M KernelLaunch := do
  let allocatedMemory ← checkedMemory p
  Source.decodeNativeInputSourceLaunch Kernels.SimpleMegakernel.Source.module
    parameterSymbols {} geometry profile allocatedMemory (NativeMemory.parameterBase p other)
    (NativeInput.hostBytes p) [NativeMemory.counterBuffer p]

/-- Checked allocation metadata and actual host/device input bytes lead to
the original contract. Neither ticket order nor output initialization is
assumed; the same candidate witnesses Consistent and Complete. -/
theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (other : InitialMemory)
    (noWrap : ∀ cell, p.base cell + 4 ≤ 2^64)
    (aligned : ∀ cell, p.base cell % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 4 ≤ p.base last ∨ p.base last + 4 ≤ p.base first) :
    ∃ launched : KernelLaunch, decode p profile other = .ok launched ∧
      Pre p launched.initial ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete → Post e.observe) ∧
      (∃ e : ObservedExecution launched, Consistent e ∧ e.execution.Complete) := by
  obtain ⟨launched, decoded, pre, correct, nonvacuous⟩ :=
    NativeMemory.native_correctness_and_nonvacuity p profile other noWrap aligned disjoint
  refine ⟨launched, ?_, pre, correct, nonvacuous⟩
  simpa only [decode, checked_memory_matches p noWrap disjoint, bind, Except.bind] using decoded

/-- This source launch and original Pre instance do not depend on the
correctness or nonvacuity theorem. The output cells retain arbitrary bytes. -/
theorem pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ p launched, decode p profile other = .ok launched ∧ Pre p launched.initial := by
  have pre := demo_pre other
  refine ⟨demoParams, kernel demoParams profile (NativeMemory.initial demoParams other), ?_, ?_⟩
  · simpa only [decode, checked_memory_matches demoParams pre.noWrap pre.disjoint,
      bind, Except.bind] using
      NativeMemory.native_source_launch demoParams profile other pre.noWrap pre.aligned pre.disjoint
  · exact NativeMemory.original_pre_from_native_inputs demoParams other
      pre.noWrap pre.aligned pre.disjoint

#print axioms pointer_toNat
#print axioms regions_valid
#print axioms layout_matches
#print axioms checked_memory_matches
#print axioms correctness_and_nonvacuity
#print axioms pre_satisfiable
end
end SimpleMegakernel.Unified.NativeAllocation
