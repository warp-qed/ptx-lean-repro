import Frontend.Scalar
import Common.PTX.Semantics.CvtaParam
namespace PTX.Model.Source

/-- Real entry-parameter cvta, including source symbols resolved as ADDRESSES.
Other cvta directions/state spaces and var+offset syntax remain explicit
unsupported forms rather than being mistaken for a load or integer move. -/
def decodeCvtaParamOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode:=do
  let (space,type)←match opcodeTokens opcode with
    | ["cvta",space,type]=>pure (space,type)
    | _=>throw "unsupported cvta form"
  unless space="param" ∨ space="param::entry" do throw "only entry-parameter-to-generic cvta is connected"
  let (width,scalarType)←match type with
    | "u32"=>pure (AddressWidth.b32,ScalarType.unsigned .w32)
    | "u64"=>pure (AddressWidth.b64,ScalarType.unsigned .w64)
    | _=>throw "cvta.param needs u32 or u64 source/destination"
  let [destination,source]:=operands | throw "cvta.param needs two operands"
  match source with
  | .register _ | .symbol _=>pure ()
  | _=>throw "cvta.param source syntax requires an address register or parameter symbol"
  let source←moveSource env scalarType source
  match source with
  | .special _=>throw "cvta.param requires a parameter address register or symbol"
  | _=>pure ()
  return .cvtaParam ⟨width,←destinationRegister env width.bits destination,source⟩
end PTX.Model.Source
