import Common.PTX.Semantics.Tma2D

namespace PTX.Tests.Tma2D
open PTX.Model

def descriptor : TensorMap2D :=
  ⟨.f16, 4096#64, 64, 64, 128, 8, 5, 2, .none⟩

theorem host_properties_valid : descriptor.valid := by decide

theorem traversed_height_is_ceil : descriptor.rows = 3 := by decide

theorem complete_count_uses_actual_elements : descriptor.transferBytes = 48 := by decide

theorem global_pitch_and_traversal_are_independent :
    descriptor.sourceByte 0 0 7 2 = some 4622 := by decide

theorem negative_signed_origin_is_not_unsigned_wrap :
    descriptor.sourceByte (-8) 0 0 0 = none := by decide

theorem row_crossing_tensor_boundary_has_no_source :
    descriptor.sourceByte 0 63 0 1 = none := by decide

theorem nonzero_swizzle_start_changes_first_sector :
    ({ descriptor with swizzle := .b128 }).sharedByte 128#64 0 = 144#64 := by decide

theorem swizzle_requires_padding_beyond_packed_tile :
    ({ descriptor with swizzle := .b128 }).sharedByte 128#64 16 = 176#64 := by decide

theorem oracle_tensor_map_is_distinct_from_scalar (map : TensorMap2D) :
    MachineState.readOracle (fun _ => .tensorMap2D map) 0 = .error .oracleType := by rfl

end PTX.Tests.Tma2D
