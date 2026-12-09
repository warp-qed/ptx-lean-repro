import Common.PTX.Base.ParameterTensorMapInput
namespace PTX.Model.Tests.ParameterTensorMapInput
open EntryParameters

theorem complete_host_object_decodes (map : TensorMap2D) :
    decodeTensorMapPayload ⟨128,by decide,SymbolicByte.tensorMapFragment map⟩=some map:=
  decodeTensorMapPayload_complete map

theorem raw_zero_bytes_not_guessed_as_descriptor :
    decodeTensorMapPayload ⟨128,by decide,fun _=>.bits 0⟩=none:=by
  simp [decodeTensorMapPayload,decodeTensorMapFragments]

theorem partial_object_rejected (map : TensorMap2D) :
    decodeTensorMapPayload ⟨1,by decide,fun _=>.tensorMapFragment map ⟨0,by decide⟩⟩=none:=by
  simp [decodeTensorMapPayload]
end PTX.Model.Tests.ParameterTensorMapInput
