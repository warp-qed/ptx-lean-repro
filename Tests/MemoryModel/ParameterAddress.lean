import Common.PTX.Base.ParameterAddress
namespace PTX.Model.Tests.ParameterAddress

def widths : AddressWidths:=⟨.b64,.b64,.b64,.b32,.b32,.b64⟩
def issuer : ThreadId:=⟨⟨⟨0,0,0⟩,0⟩,0,⟨0,by decide⟩⟩
def window : AddressWindow:=⟨.launch ⟨0,0⟩,.generic,4096,268,by decide,by decide,.kernelParam 0 0⟩
def model : AddressModel:=⟨widths,[window]⟩

theorem generic_resolution_stays_global : model.resolve issuer .generic 4224=
    some ⟨.global 0,4224⟩:=rfl

theorem generic_parameter_alias_recognized : model.entryParameterAddress issuer .generic 4224=
    .ok (some ⟨.kernelParam 0 0,128⟩):=by decide

theorem explicit_global_alias_recognized : model.entryParameterAddress issuer .global 4224=
    .ok (some ⟨.kernelParam 0 0,128⟩):=by decide

theorem ordinary_global_address_is_not_parameter : model.entryParameterAddress issuer .global 8192=.ok none:=by decide

theorem cvta_param_uses_actual_window : (model.parameterToGeneric issuer 128).map
    (fun converted=>converted.address)=.ok 4224:=by decide

/-- Both sides of an ordinary/immutable boundary are checked. These address
classification checks do not add asynchronous programs or proof witnesses. -/
def narrowWindow : AddressWindow:=
  ⟨.launch ⟨0,0⟩,.generic,4100,4,by decide,by decide,.kernelParam 0 0⟩
def narrowModel : AddressModel:=⟨widths,[narrowWindow]⟩

theorem ordinary_start_crossing_parameter_rejected :
    narrowModel.parameterSpanCompatible issuer .global 4096 8=false:=by decide

theorem fixed_start_crossing_parameter_end_rejected :
    model.parameterSpanCompatible issuer .generic 4352 128=false:=by decide

theorem complete_descriptor_span_accepted :
    model.parameterSpanCompatible issuer .generic 4224 128=true:=by decide

theorem ordinary_span_accepted :
    model.parameterSpanCompatible issuer .global 8192 16=true:=by decide
end PTX.Model.Tests.ParameterAddress
