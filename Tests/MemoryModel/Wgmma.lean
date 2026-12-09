import Common.PTX.Execution.RegisterAccess
import Common.PTX.MemoryModel.Protocols.WgmmaControl
import Common.PTX.Base.Layouts.WgmmaLayout

namespace PTX.Tests.Wgmma
open PTX.Model

theorem largest_n_last_accumulator :
    wgmma64C ⟨31, by decide⟩ ⟨127, by decide⟩ ⟨127, by decide⟩ =
      ⟨⟨63, by decide⟩, ⟨255, by decide⟩⟩ := by decide

theorem smallest_n_last_accumulator :
    wgmma64C ⟨0, by decide⟩ ⟨127, by decide⟩ ⟨3, by decide⟩ =
      ⟨⟨63, by decide⟩, ⟨7, by decide⟩⟩ := by decide

theorem register_a_last_fragment :
    wgmma64A ⟨127, by decide⟩ ⟨7, by decide⟩ =
      ⟨⟨63, by decide⟩, ⟨15, by decide⟩⟩ := by decide

/-- CuTe raw_pointer_cast returns the address before swizzle; even coordinate
zero can dereference a different byte. This rejects the mistaken inverse-
swizzle-of-start interpretation. -/
theorem raw_start_is_swizzled :
    wgmmaAddressFromOffset .b128 0#3 128#64 0#64 = 144#64 := by decide

/-- This checks the current nonzero-pattern-origin interpretation algebra.
It is not an independent hardware conformance test. -/
theorem nonzero_base_resets_pattern_row :
    wgmmaAddressFromOffset .b128 1#3 128#64 0#64 = 128#64 := by decide

theorem raw_submatrix_pointer_is_not_physical_start :
    wgmmaAddressFromOffset .b128 0#3 144#64 0#64 = 128#64 := by decide

theorem tma_buffer_with_nonzero_row_phase :
    wgmmaAddressFromOffset .b128 0#3 512#64 0#64 = 576#64 := by decide

theorem tma_buffer_next_raw_row :
    wgmmaAddressFromOffset .b128 0#3 512#64 128#64 = 720#64 := by decide

theorem false_guard_does_not_touch_store_operands :
    (Instruction.mk (some ⟨0, false⟩)
      (.store ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩,
        .register 32, ⟨.register 31, 0⟩⟩)).registerFootprint
      { registers := fun _ => some (.predicate false) } = ⟨[0], []⟩ := by rfl

theorem wgmma_fence_is_register_control (point : ProgramPoint) (pc : Nat) :
    let event : Event SymbolicByte :=
      ⟨.program point, .wgmmaControl ⟨pc, .fence⟩⟩
    event.hasAcquire = false ∧ event.hasRelease = false ∧ event.scope? = none := by
  exact ⟨rfl, rfl, rfl⟩

end PTX.Tests.Wgmma
