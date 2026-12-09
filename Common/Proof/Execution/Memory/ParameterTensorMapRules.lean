import Common.PTX.Base.ParameterTensorMapInput
import Common.PTX.Base.ParameterInputRules
namespace PTX.Model.EntryParameters
/-- Recover a by-value map from the actual complete immutable input image.
Neither an Oracle value nor any expected kernel result is an argument. -/
theorem readTensorMap_of_image (image : EntryParameterImage) (address : ByteAddress)
    (map : TensorMap2D) (bound : address.offset.toNat+128≤2^64)
    (bytes : ∀ i : Fin 128,image ⟨address.space,address.offset+BitVec.ofNat 64 i.val⟩=
      some (.tensorMapFragment map i)) :
    readTensorMap image address=some (map,⟨128,by decide,SymbolicByte.tensorMapFragment map⟩):=by
  have input:=readBytes_of_image image address
    ⟨128,by decide,SymbolicByte.tensorMapFragment map⟩ bound bytes
  unfold readTensorMap
  rw [input]
  simp only [bind,Option.bind]
  rw [decodeTensorMapPayload_complete]
  rfl
#print axioms readTensorMap_of_image
end PTX.Model.EntryParameters
