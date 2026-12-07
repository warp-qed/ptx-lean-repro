import Frontend.Module

namespace PTX.Model.Source

/-- PTX9.4 §5.1.6.1 explicitly excludes creating generic constant-variable
pointers with cvta.const when constant-buffer pointers are kernel inputs.
This checks the represented source combination, including unreachable or
predicated instructions. It is not a native-ABI or arbitrary-pointer theorem. -/
def validateSourceConstantPointerConversions (parameters : List ParameterDecl)
    (program : List Instruction) : M Unit := do
  let constantBufferInput := parameters.any fun parameter =>
    parameter.pointer.any fun pointer => pointer.space == some .constant
  let createsGenericConstant := program.any fun instruction =>
    match instruction.opcode with
    | .addressConversion conversion =>
        conversion.direction == .toGeneric && conversion.space == .constant
    | _ => false
  if constantBufferInput && createsGenericConstant then
    throw "cvta.const is unsupported with constant-buffer pointer kernel parameters"
  else pure ()

end PTX.Model.Source
