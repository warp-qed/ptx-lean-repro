import Common.PTX.Base.Codec
namespace PTX.Model

/-- Successful scalar encodings have the byte width of the instruction's
declared memory type, including packed symbolic half words. -/
theorem encodeBitScalar_size (width : IntegerWidth) (value : Scalar) (encoded : EncodedScalar)
    (encoding : encodeBitScalar width value=some encoded) : encoded.size=width.bytes := by
  cases value with
  | bits n bits=>
    simp only [encodeBitScalar] at encoding
    split at encoding
    · cases encoding;rfl
    · cases encoding
  | _=>cases encoding

theorem encodeRawScalar_size (width : IntegerWidth) (value : Scalar) (encoded : EncodedScalar)
    (encoding : encodeRawScalar width value=some encoded) : encoded.size=width.bytes := by
  cases value with
  | predicate bit=>cases encoding
  | bits n bits=>exact encodeBitScalar_size width (.bits n bits) encoded encoding
  | real format value=>
    simp only [encodeRawScalar] at encoding
    split at encoding
    · rename_i allowed
      cases encoding
      cases format <;> cases width <;>
        simp_all [FloatFormat.isHalf,FloatFormat.bytes,IntegerWidth.bytes,IntegerWidth.bits]
    · cases encoding
  | packedReal format lanes values=>
    simp only [encodeRawScalar] at encoding
    split at encoding
    · rename_i allowed
      cases encoding
      exact allowed.2.2
    · cases encoding

theorem encodeMemoryValue_memoryBytes (type : ScalarType) (value : Scalar) (encoded : EncodedScalar)
    (encoding : encodeMemoryValue type value=some encoded) :
    type.memoryBytes=some encoded.size := by
  cases type with
  | pred=>cases encoding
  | raw width=>
    exact congrArg some (encodeRawScalar_size width value encoded encoding).symm
  | unsigned width=>
    exact congrArg some (encodeBitScalar_size width value encoded encoding).symm
  | signed width=>
    exact congrArg some (encodeBitScalar_size width value encoded encoding).symm
  | float format=>
    cases value with
    | bits width bits=>
      simp only [encodeMemoryValue] at encoding
      split at encoding
      · cases encoding;rfl
      · cases encoding
    | real actual number=>
      simp only [encodeMemoryValue] at encoding
      split at encoding
      · cases encoding;rfl
      · cases encoding
    | _=>cases encoding

theorem encoded_size_of_memoryBytes (type : ScalarType) (value : Scalar) (encoded : EncodedScalar)
    (encoding : encodeMemoryValue type value=some encoded) (bytes : Nat)
    (declared : type.memoryBytes=some bytes) : encoded.size=bytes :=
  Option.some.inj ((encodeMemoryValue_memoryBytes type value encoded encoding).symm.trans declared)

#print axioms encodeBitScalar_size
#print axioms encodeRawScalar_size
#print axioms encodeMemoryValue_memoryBytes
#print axioms encoded_size_of_memoryBytes
end PTX.Model
