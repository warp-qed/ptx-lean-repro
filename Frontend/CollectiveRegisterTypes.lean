import Frontend.OperandRegisterTypes

namespace PTX.Model.Source

/-- Fragment tuple arity is checked by the actual matrix decoder.
Every component must also satisfy its semantic operand TYPE. Packed .b32
and descriptor .b64 operands retain Table26 bit-size compatibility; they
are not incorrectly treated as scalar .f32 or address .u64 operands. -/
def validateCollectiveRegisterTuple (classes : List DeclaredRegClass)
    (type : ScalarType) : PTX.Syntax.Operand → M Unit
  | .vector operands=>operands.forM (validateScalarDestinationRegister classes type)
  | _=>throw "collective operand requires a declared register tuple"

/-- Declaration-family checks for the represented m16n8k16/ldmatrix/WGMMA
forms. Shape, qualifiers, target, scale and tuple counts remain checked by
their existing decoders; unsupported forms cannot enter via this validator. -/
def validateCollectiveRegisterTypes (classes : List DeclaredRegClass) :
    PTX.Syntax.Statement → M Unit
  | .instruction _ opcode operands=>do
      match opcodeTokens opcode,operands with
      | "mma"::_,[destination,a,b,accumulator]=>do
          validateCollectiveRegisterTuple classes (.float .f32) destination
          validateCollectiveRegisterTuple classes (.raw .w32) a
          validateCollectiveRegisterTuple classes (.raw .w32) b
          validateCollectiveRegisterTuple classes (.float .f32) accumulator
      | "ldmatrix"::_,[destination,address]=>do
          validateCollectiveRegisterTuple classes (.raw .w32) destination
          validateMemoryAddressRegister classes address
      | "wgmma"::"mma_async"::_,[destination,a,b,_,_,_,_]=>do
          validateCollectiveRegisterTuple classes (.float .f32) destination
          validateCollectiveRegisterTuple classes (.raw .w32) a
          validateScalarDestinationRegister classes (.raw .w64) b
      | "wgmma"::"mma_async"::_,[destination,a,b,_,_,_,_,_]=>do
          validateCollectiveRegisterTuple classes (.float .f32) destination
          validateScalarDestinationRegister classes (.raw .w64) a
          validateScalarDestinationRegister classes (.raw .w64) b
      | _,_=>pure ()
  | _=>pure ()

end PTX.Model.Source
