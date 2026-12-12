import Common.PTX.Base.Codec
namespace PTX.Model.ScalarType
/-- An accepted unsigned memory value retains its declared bit width.
No bit reinterpretation,numeric approximation or Oracle restriction is used. -/
theorem unsigned_memory_word (typeWidth : IntegerWidth) (value : Scalar)
    (typed : (ScalarType.unsigned typeWidth).acceptsMemoryRead value) :
    ∃ word : BitVec typeWidth.bits,value=.bits typeWidth.bits word := by
  cases value with
  | bits actualWidth word=>
    change actualWidth=typeWidth.bits at typed
    cases typed
    exact ⟨word,rfl⟩
  | predicate _ | real _ _ | packedReal _ _ _=>
    simp [acceptsMemoryRead,accepts] at typed
#print axioms unsigned_memory_word
end PTX.Model.ScalarType
