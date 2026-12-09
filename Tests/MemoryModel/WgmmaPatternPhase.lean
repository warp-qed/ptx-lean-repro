import Common.Proof.Execution.Collectives.WgmmaPatternPhaseRules

namespace PTX.Tests.WgmmaPatternPhase
open PTX.Model

/-- A checkedfieldinterpretation,not hardwareconformance. Nonzero phase
changes elements aftertheorigin too,andisnotan XORoftherawrowwithbase. -/
theorem nonzero_phase_changes_following_rows :
    wgmmaAddressFromOffset .b128 1#3 128#64 128#64=272#64 ∧
      wgmmaAddressFromOffset .b64 1#3 128#64 128#64=272#64 ∧
      (256#64 ^^^ ((((256#64 >>> 7) ^^^ 1#64) &&& 7#64) <<< 4))=304#64 :=
  ⟨by decide,by decide,by decide⟩

theorem phase_wraps_below_origin :
    wgmmaAddressFromOffset .b128 7#3 0#64 0#64=16#64 ∧
      wgmmaAddressFromOffset .b64 3#3 0#64 0#64=16#64 :=
  ⟨by decide,by decide⟩

theorem higher_base_bits_are_phase_equivalent_in_smaller_modes :
    (∀ start offset,wgmmaAddressFromOffset .b32 5#3 start offset=
      wgmmaAddressFromOffset .b32 1#3 start offset) ∧
    (∀ start offset,wgmmaAddressFromOffset .b64 5#3 start offset=
      wgmmaAddressFromOffset .b64 1#3 start offset) := by
  constructor
  · intro start offset
    exact wgmma_pattern_origin_periodic .b32 _ _ _ (by decide)
  · intro start offset
    exact wgmma_pattern_origin_periodic .b64 _ _ _ (by decide)

theorem encoding_retains_mode_boundary_exception :
    wgmmaBaseFromPatternStart .b32 256=some 0#3 ∧
      wgmmaBaseFromPatternStart .b64 512=some 0#3 ∧
      wgmmaBaseFromPatternStart .b128 512=some 4#3 ∧
      wgmmaBaseFromPatternStart .b128 1152=some 1#3 :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The descriptor'smatrixstartandthepatternoriginaredifferentinputs.
This descriptor uses nonzero baseandbothmajorordersreachthenextphase. -/
def descriptor : WgmmaDescriptor := WgmmaDescriptor.encode ⟨8#14,2#14,64#14,1#3,1#2⟩

theorem decoded_descriptor_both_major_orders :
    descriptor.fields.base=1#3 ∧ descriptor.startBytes=128#64 ∧
      wgmmaOperandByteAddress descriptor .b16 .k 1 0=272#64 ∧
      wgmmaOperandByteAddress descriptor .b16 .mn 0 1=272#64 :=
  ⟨rfl,rfl,by decide,by decide⟩

theorem later_pattern_period_has_same_complete_address_function :
    ∀ start offset,
      wgmmaAddressFromOffset .b128 1#3 start offset=
        wgmmaPatternPermutation .b128 1152#64 (start+offset) := by
  intro start offset
  exact wgmma_address_eq_encoded_pattern .b128 1152 1#3
    (by decide) rfl start offset

#print axioms nonzero_phase_changes_following_rows
#print axioms phase_wraps_below_origin
#print axioms higher_base_bits_are_phase_equivalent_in_smaller_modes
#print axioms encoding_retains_mode_boundary_exception
#print axioms decoded_descriptor_both_major_orders
#print axioms later_pattern_period_has_same_complete_address_function
end PTX.Tests.WgmmaPatternPhase
