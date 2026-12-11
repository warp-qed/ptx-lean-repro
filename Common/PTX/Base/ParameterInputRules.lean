import Common.PTX.Base.ParameterInput

namespace PTX.Model
namespace EntryParameters
set_option maxHeartbeats 2000000

theorem readBytes_of_image (image : EntryParameterImage) (address : ByteAddress)
    (payload : EncodedScalar) (bound : address.offset.toNat+payload.size≤2^64)
    (bytes : ∀ i,image ⟨address.space,address.offset+BitVec.ofNat 64 i.val⟩=some (payload.bytes i)) :
    readBytes image address payload.size payload.positive=some payload := by
  rcases payload with ⟨size,positive,data⟩
  change address.offset.toNat+size≤2^64 at bound
  change ∀ i : Fin size,image ⟨address.space,address.offset+BitVec.ofNat 64 i.val⟩=some (data i) at bytes
  change readBytes image address size positive=some ⟨size,positive,data⟩
  have present : ∀ i : Fin size,(image ⟨address.space,address.offset+BitVec.ofNat 64 i.val⟩).isSome := by
    intro i
    rw [bytes i]
    rfl
  unfold readBytes
  dsimp only
  rw [if_pos ⟨bound,present⟩]
  simp only [bytes,Option.getD_some]

#print axioms readBytes_of_image

theorem readValue_sound (image : EntryParameterImage) (address : ByteAddress)
    (type : ScalarType) (value : Scalar) (payload : EncodedScalar)
    (read : readValue image address type=some (value,payload)) :
    type.acceptsMemoryRead value ∧ encodeMemoryValue type value=some payload := by
  unfold readValue at read
  cases hshape : storageShape type with
  | none=>simp [hshape] at read
  | some shape=>
    cases bytes : readBytes image address shape.val shape.property with
    | none=>simp [hshape,bytes] at read
    | some encoded=>
      cases decoded : decodePayload type encoded with
      | none=>simp [hshape,bytes,decoded] at read
      | some actual=>
        simp [hshape,bytes,decoded] at read
        have sound:=decodePayload_sound type encoded actual decoded
        rcases read with ⟨rfl,rfl⟩
        exact sound

theorem assembleLittleEndian_getLsbD (n : Nat) (bytes : Fin n → BitVec 8) (i : Nat) (within : i<8*n) :
    (assembleLittleEndian n bytes).getLsbD i=(bytes ⟨i/8,by omega⟩).getLsbD (i%8) := by
  unfold assembleLittleEndian
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,List.getElem?_ofFn,within]

theorem assembleLittleEndian_bitBytes (n : Nat) (value : BitVec (8*n)) :
    assembleLittleEndian n (bitBytes n value)=value := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i within
  rw [assembleLittleEndian_getLsbD n _ i within]
  simp only [bitBytes,BitVec.getLsbD_extractLsb',show i%8<8 by omega,decide_true,Bool.true_and]
  congr 1
  omega

theorem decodeBits_integerBytes (n : Nat) (value : BitVec (8*n)) :
    decodeBits n (integerBytes n value)=some value := by
  simpa [decodeBits,integerBytes,byteBits] using congrArg some (assembleLittleEndian_bitBytes n value)

theorem decodeCandidate_unsigned (width : IntegerWidth) (value : BitVec width.bits) :
    decodeCandidate (.unsigned width) (encodeInteger width value)=some (.bits width.bits value) := by
  cases width with
  | w8=>
    change BitVec 8 at value
    change (decodeBits 1 (integerBytes 1 value)).bind (fun bits=>some (Scalar.bits 8 bits))=some (Scalar.bits 8 value)
    rw [decodeBits_integerBytes]
    rfl
  | w16=>
    change BitVec 16 at value
    change (decodeBits 2 (integerBytes 2 value)).bind (fun bits=>some (Scalar.bits 16 bits))=some (Scalar.bits 16 value)
    rw [decodeBits_integerBytes]
    rfl
  | w32=>
    change BitVec 32 at value
    change (decodeBits 4 (integerBytes 4 value)).bind (fun bits=>some (Scalar.bits 32 bits))=some (Scalar.bits 32 value)
    rw [decodeBits_integerBytes]
    rfl
  | w64=>
    change BitVec 64 at value
    change (decodeBits 8 (integerBytes 8 value)).bind (fun bits=>some (Scalar.bits 64 bits))=some (Scalar.bits 64 value)
    rw [decodeBits_integerBytes]
    rfl
  | w128=>
    change BitVec 128 at value
    change (decodeBits 16 (integerBytes 16 value)).bind (fun bits=>some (Scalar.bits 128 bits))=some (Scalar.bits 128 value)
    rw [decodeBits_integerBytes]
    rfl

theorem decodePayload_unsigned (width : IntegerWidth) (value : BitVec width.bits) :
    decodePayload (.unsigned width) (encodeInteger width value)=some (.bits width.bits value) := by
  unfold decodePayload
  rw [decodeCandidate_unsigned]
  have typed : (ScalarType.unsigned width).accepts (.bits width.bits value):=rfl
  have encoded : encodeMemoryValue (.unsigned width) (.bits width.bits value)=some (encodeInteger width value) := by
    cases width <;> rfl
  simp [ScalarType.acceptsMemoryRead,typed,encoded]

#print axioms readValue_sound
#print axioms assembleLittleEndian_bitBytes
#print axioms decodeBits_integerBytes
#print axioms decodePayload_unsigned
#print axioms decodePayload_sound
end EntryParameters
end PTX.Model
