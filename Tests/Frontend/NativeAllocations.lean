import Frontend.NativeAllocationRules

namespace PTX.Model.Tests.NativeAllocations
open PTX.Model.Source

/-- Compatible overlap and a disjoint virtual alias resolve to one actual byte. -/
def views : List NativeAllocation :=
  [⟨.global 0, 100, 8, 4, 20⟩, ⟨.global 0, 104, 8, 4, 24⟩,
   ⟨.global 0, 1000, 4, 4, 24⟩]

example : nativeAllocationsValid views := by decide
example : nativeAllocationLayout views ⟨.global 0, 106⟩ = some ⟨4, 26⟩ := by decide
example : nativeAllocationLayout views ⟨.global 0, 1002⟩ = some ⟨4, 26⟩ := by decide

/-- The same virtual overlap cannot silently select a conflicting allocation. -/
example : checkedNativeAllocationLayout
    [⟨.global 0, 100, 8, 4, 0⟩, ⟨.global 0, 104, 8, 5, 0⟩] =
      .error "native allocation table wraps an address space or gives conflicting physical mappings" := by
  rfl

/-- A zero-size view never conflicts with an actual allocation. -/
example : nativeAllocationsValid
    [⟨.global 0, 104, 0, 99, 0⟩, ⟨.global 0, 100, 8, 4, 0⟩] := by decide

/-- Address width is checked before the generic64-bit layout constructor. -/
def shared32 : AddressModel := ⟨⟨.b64, .b64, .b64, .b32, .b32, .b64⟩, []⟩
def owner : CTAId := ⟨⟨0, 0, 0⟩, 0⟩

example : checkedNativeAllocationMemory shared32 (fun _ => none)
    [⟨.shared owner, 4294967295, 2, 7, 0⟩] =
      .error "native allocation exceeds its configured state-space address width" := by rfl

example : checkedNativeAllocationMemory shared32 (fun _ => none)
    [⟨.global 0, 18446744073709551615, 2, 7, 0⟩] =
      .error "native allocation exceeds its configured state-space address width" := by rfl

end PTX.Model.Tests.NativeAllocations
