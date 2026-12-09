import Frontend.CvtaParam
import Common.PTX.Semantics.AddressConversion

namespace PTX.Model.Source

def sourceCvtaSpace : String → M AddressSpace
  | "global"=>pure .global
  | "const"=>pure .constant
  | "local"=>pure .local
  | "shared" | "shared::cta"=>pure .sharedCTA
  | "param" | "param::entry"=>pure .param
  | _=>throw "unsupported cvta state space; cluster conversion is not connected"

def cvtaSourceOperand (env : OperandEnvironment) (width : AddressWidth)
    (direction : CvtaDirection) (operand : PTX.Syntax.Operand) : M PTX.Model.Operand:=do
  let type : ScalarType:=.unsigned (if width=.b64 then .w64 else .w32)
  match direction,operand with
  | .fromGeneric,.register name | .fromGeneric,.symbol name=>
      return .register (←typedRegister env.registers width.bits name)
  | .toGeneric,.register _ | .toGeneric,.symbol _=>
      let source←moveSource env type operand
      match source with
      | .special _=>throw "cvta source requires an ordinary address register"
      | _=>pure source
  | .toGeneric,.offset sign (.symbol name) offset=>
      unless (regMatches env.registers 0 name.toList).isEmpty do
        throw "cvta variable+offset requires a storage symbol"
      let base←addressBase env (.symbol name)
      let .immediate (.bits actual value):=base | throw "cvta storage relocation required"
      unless actual=width.bits do throw "cvta storage address width mismatch"
      let offset←integerConstant offset
      let offset←match sign with
        | "+"=>pure offset | "-"=>pure (-offset)
        | _=>throw "cvta variable offset requires + or -"
      unless -(2^31 : Int)≤offset ∧ offset<(2^31 : Nat) do
        throw "cvta variable offset must fit signed32"
      pure (.immediate (.bits width.bits
        ((value.setWidth width.bits)+(BitVec.ofInt width.bits offset))))
  | _,_=>throw "cvta source requires a register or supported storage symbol"

/-- Preserve the existing checked param-to-generic form for unchanged source.
Other connected conversions use the same launch addressing metadata and
their explicit direction; an unsupported space never becomes a move. -/
def decodeAddressConversionOpcode (env : OperandEnvironment)
    (opcode : String) (operands : List PTX.Syntax.Operand) : M Opcode:=do
  let tokens:=opcodeTokens opcode
  if (tokens=["cvta","param","u32"] || tokens=["cvta","param","u64"] ||
      tokens=["cvta","param::entry","u32"] || tokens=["cvta","param::entry","u64"]) &&
      !(operands.any (fun operand=>match operand with | .offset ..=>true | _=>false)) then
    return ←decodeCvtaParamOpcode env opcode operands
  let (direction,space,type)←match tokens with
    | ["cvta",space,type]=>pure (CvtaDirection.toGeneric,space,type)
    | ["cvta","to",space,type]=>pure (CvtaDirection.fromGeneric,space,type)
    | _=>throw "unsupported cvta qualifiers"
  let space←sourceCvtaSpace space
  let width←match type with
    | "u32"=>pure AddressWidth.b32 | "u64"=>pure AddressWidth.b64
    | _=>throw "cvta requires u32/u64 source and destination"
  let [destination,source]:=operands | throw "cvta requires exactly two operands"
  return .addressConversion ⟨direction,space,width,
    ←destinationRegister env width.bits destination,
    ←cvtaSourceOperand env width direction source⟩

end PTX.Model.Source
