import Common.PTX.Base.ParameterImageRules
namespace PTX.Model.EntryParameters
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Decode the existing opaque symbolic tensor-map representation from ALL
128 input fragments. It does not guess a map from raw bits, accept a lone
fragment, replace malformed data, or infer a desired matrix result. The
CUDA binary encoding of the opaque object remains an external correspondence. -/
noncomputable def decodeTensorMapFragments (bytes : Fin 128 → SymbolicByte) : Option TensorMap2D:=by
  classical
  exact match bytes ⟨0,by decide⟩ with
  | .tensorMapFragment map _=>
      if ∀ i,bytes i=.tensorMapFragment map i then some map else none
  | _=>none

theorem decodeTensorMapFragments_sound (bytes : Fin 128 → SymbolicByte) (map : TensorMap2D)
    (decoded : decodeTensorMapFragments bytes=some map) :
    ∀ i,bytes i=.tensorMapFragment map i:=by
  classical
  unfold decodeTensorMapFragments at decoded
  cases first : bytes ⟨0,by decide⟩ <;> simp only [first] at decoded
  · cases decoded
  · cases decoded
  · split at decoded
    · cases decoded;assumption
    · cases decoded

theorem decodeTensorMapFragments_complete (map : TensorMap2D) :
    decodeTensorMapFragments (SymbolicByte.tensorMapFragment map)=some map:=by
  classical
  simp [decodeTensorMapFragments]

noncomputable def decodeTensorMapPayload (payload : EncodedScalar) : Option TensorMap2D:=
  if size : payload.size=128 then
    decodeTensorMapFragments (fun i=>payload.bytes (i.cast size.symm)) else none

theorem decodeTensorMapPayload_sound (payload : EncodedScalar) (map : TensorMap2D)
    (decoded : decodeTensorMapPayload payload=some map) :
    ∃ size : payload.size=128,∀ i : Fin 128,
      payload.bytes (i.cast size.symm)=.tensorMapFragment map i:=by
  unfold decodeTensorMapPayload at decoded
  split at decoded
  · rename_i size
    exact ⟨size,decodeTensorMapFragments_sound _ map decoded⟩
  · cases decoded

theorem decodeTensorMapPayload_complete (map : TensorMap2D) :
    decodeTensorMapPayload ⟨128,by decide,SymbolicByte.tensorMapFragment map⟩=some map:=by
  unfold decodeTensorMapPayload
  rw [dif_pos rfl]
  exact decodeTensorMapFragments_complete map

/-- This is the immutable input-image reader. The caller must first resolve
entry-parameter storage, as for ordinary readValue. No Oracle or output
specification is accepted here. Transfer validity is checked by TMA itself. -/
noncomputable def readTensorMap (image : EntryParameterImage) (address : ByteAddress) :
    Option (TensorMap2D × EncodedScalar):=do
  let payload←readBytes image address 128 (by decide)
  let map←decodeTensorMapPayload payload
  pure (map,payload)

theorem readTensorMap_image (image : EntryParameterImage) (address : ByteAddress)
    (map : TensorMap2D) (payload : EncodedScalar)
    (read : readTensorMap image address=some (map,payload)) :
    ∀ i : Fin payload.size,
      image ⟨address.space,address.offset+BitVec.ofNat 64 i.val⟩=some (payload.bytes i):=by
  unfold readTensorMap at read
  cases bytes : readBytes image address 128 (by decide) with
  | none=>simp [bytes] at read
  | some actual=>
    cases decoded : decodeTensorMapPayload actual with
    | none=>simp [bytes,decoded] at read
    | some result=>
      have input:= (readBytes_image image address 128 (by decide) actual bytes).2.2
      simp [bytes,decoded] at read
      rcases read with ⟨rfl,rfl⟩
      exact input

end PTX.Model.EntryParameters
