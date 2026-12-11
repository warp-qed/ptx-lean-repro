import Frontend.NativeAllocationRules
import Kernels.FlashAttention.NativeCertificate

namespace FlashAttention.NativeAllocation
open PTX.Model FlashAttention.NativeMemory
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Runtime-sized Q/K/V/O views and the original48-byte parameter storage.
Empty-buffer exceptions and the actual Scale encoding remain unchanged. -/
def regions (p : Params) : List Source.NativeAllocation :=
  [⟨.global p.launch.device, p.q, 4*p.elements .q, 0, 0⟩,
   ⟨.global p.launch.device, p.k, 4*p.elements .k, 1, 0⟩,
   ⟨.global p.launch.device, p.v, 4*p.elements .v, 2, 0⟩,
   ⟨.global p.launch.device, p.o, 4*p.elements .o, 3, 0⟩,
   ⟨.kernelParam p.launch.device p.launch.grid, 0, 48, 4, 0⟩]

theorem regions_valid (p : Params) (conditions : LayoutConditions p) :
    Source.nativeAllocationsValid (regions p) := by
  have hqk := conditions.disjoint .q .k (by decide)
  have hqv := conditions.disjoint .q .v (by decide)
  have hqo := conditions.disjoint .q .o (by decide)
  have hkv := conditions.disjoint .k .v (by decide)
  have hko := conditions.disjoint .k .o (by decide)
  have hvo := conditions.disjoint .v .o (by decide)
  simp only [Params.pointer] at hqk hqv hqo hkv hko hvo
  constructor
  · intro region member
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using conditions.noWrap .q
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using conditions.noWrap .k
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using conditions.noWrap .v
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using conditions.noWrap .o
    · change 48 ≤ 2^64
      decide
  · intro left leftMember right rightMember
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at leftMember rightMember
    rcases leftMember with rfl | rfl | rfl | rfl | rfl <;>
      rcases rightMember with rfl | rfl | rfl | rfl | rfl <;>
      simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps] <;> omega

theorem layout_matches (p : Params) (image : InitialMemory) :
    Source.nativeAllocationLayout (regions p) = (memory (initial:=image) p).layout := by
  funext ⟨space, offset⟩
  cases space with
  | global device =>
      by_cases same : device = p.launch.device <;>
        simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, memory, same]
  | kernelParam device grid =>
      by_cases sameDevice : device = p.launch.device <;>
        by_cases sameGrid : grid = p.launch.grid <;>
        simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, memory, sameDevice, sameGrid]
  | constant device => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | shared owner => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | «local» owner => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | functionParam owner frame => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]

def checkedMemory (p : Params) (image : InitialMemory) : Except String MemoryEnvironment :=
  Source.checkedNativeAllocationMemory (memory (initial:=image) p).addressing
    (memory (initial:=image) p).entryParameters (regions p)

theorem checked_memory_matches (p : Params) (image : InitialMemory) (conditions : LayoutConditions p) :
    checkedMemory p image = .ok (memory (initial:=image) p) := by
  have table := regions_valid p conditions
  have fits : ∀ region ∈ regions p, region.fitsWidths (memory (initial:=image) p).addressing.widths := by
    intro region member
    have bound := table.1 region member
    cases space : region.space <;>
      simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth,
        Source.NativeAllocation.withinAddressSpace, AddressWidth.bits, memory, space] using bound
  simp only [checkedMemory, Source.checkedNativeAllocationMemory,
    Source.checkedNativeAllocationLayout, ite_eq_left fits, ite_eq_left table,
    bind, Except.bind, pure, Except.pure]
  rw [layout_matches]

def decode (p : Params) (profile : MachineProfile) (data : Inputs p) (other : InitialMemory) :
    Source.M KernelLaunch := do
  let allocatedMemory ← checkedMemory p (initial p data other)
  Source.decodeNativeInputSourceLaunch Kernels.FlashAttention.Source.module parameterSymbols {}
    (geometry p) profile allocatedMemory (parameterBase p data other)
    (NativeInput.hostBytes p data.scaleWord) (inputBuffers.map (inputBuffer p data))

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (conditions : LayoutConditions p) (data : Inputs p) (valid : data.Valid) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      decode p profile data other = .ok launched ∧
      Pre p launched.initial (realQ p data) (realK p data) (realV p data) (NativeInput.desiredAlpha data.scale) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p (realQ p data) (realK p data) (realV p data) (NativeInput.desiredAlpha data.scale) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  obtain ⟨launched, decoded, pre, correct, nonvacuous⟩ :=
    NativeMemory.native_correctness_and_nonvacuity p profile conditions data valid other
  refine ⟨launched, ?_, pre, correct, nonvacuous⟩
  simpa only [decode, checked_memory_matches p _ conditions, bind, Except.bind] using decoded

theorem pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      decode demoParams profile (zeroInputs demoParams) other = .ok launched ∧
      Pre demoParams launched.initial (fun _ _=>0) (fun _ _=>0) (fun _ _=>0) 0 := by
  obtain ⟨launched, decoded, pre⟩ := NativeMemory.native_pre_satisfiable profile other
  obtain ⟨previous, metadata⟩ := FlashAttention.pre_satisfiable (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0
  have conditions := LayoutConditions.of_pre metadata
  refine ⟨launched, ?_, pre⟩
  simpa only [decode, checked_memory_matches demoParams _ conditions, bind, Except.bind, zeroInputs] using decoded

#print axioms regions_valid
#print axioms layout_matches
#print axioms checked_memory_matches
#print axioms correctness_and_nonvacuity
#print axioms pre_satisfiable
end
end FlashAttention.NativeAllocation
