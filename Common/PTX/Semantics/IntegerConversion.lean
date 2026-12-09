import Common.PTX.Semantics.Arithmetic
namespace PTX.Model

/-- Plain integer cvt. Source/destination signedness and instruction widths
remain explicit. This describes the plain unsaturated instruction-width result.
PTX 9.4 section 6.5.1 Table 15: source-signed widening uses sext, unsigned
widening uses zext, and narrowing keeps the low bits. Destination registers
are exactly the destination instruction width in the source decoder. -/
structure IntegerConversion where
  sourceSigned : Bool
  sourceWidth : IntegerWidth
  destinationSigned : Bool
  destinationWidth : IntegerWidth
  deriving DecidableEq, Repr

def IntegerConversion.apply (conversion : IntegerConversion)
    (value : BitVec conversion.sourceWidth.bits) : BitVec conversion.destinationWidth.bits :=
  if conversion.sourceSigned then value.signExtend conversion.destinationWidth.bits
  else value.setWidth conversion.destinationWidth.bits

theorem unsigned_32_to_64_value (value : BitVec 32) :
    (IntegerConversion.apply ⟨false,.w32,false,.w64⟩ value).toNat=value.toNat := by
  simp only [IntegerConversion.apply, Bool.false_eq_true, reduceIte]
  exact BitVec.toNat_setWidth_of_le (by decide)

theorem unsigned_64_to_32_value (value : BitVec 64) :
    (IntegerConversion.apply ⟨false,.w64,false,.w32⟩ value).toNat=value.toNat%2^32 := rfl

theorem signed_32_to_64_negative :
    IntegerConversion.apply ⟨true,.w32,false,.w64⟩ (BitVec.ofInt 32 (-1))=BitVec.ofInt 64 (-1) := by
  change (BitVec.ofInt 32 (-1)).signExtend 64 = BitVec.ofInt 64 (-1)
  decide

#print axioms unsigned_32_to_64_value
#print axioms unsigned_64_to_32_value
#print axioms signed_32_to_64_negative
end PTX.Model
