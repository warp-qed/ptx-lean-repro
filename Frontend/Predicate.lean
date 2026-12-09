import Frontend.RealLiteral
import Frontend.Scalar
import Common.PTX.Syntax.Admission

namespace PTX.Model.Source

def sourcePredicateBinary : String → M PredicateBinary
  | "and"=>pure .and | "or"=>pure .or | "xor"=>pure .xor
  | _=>throw "unsupported comparison predicate combination"

/-- Preserve symbolic real immediates for f32/f64, and typed integer sources.
The common opcode retains the comparison type and optional combination. -/
noncomputable def comparisonSource (env : OperandEnvironment) (type : ScalarType)
    (operand : PTX.Syntax.Operand) : M PTX.Model.Operand :=
  match type with
  | .float .f32=>realSourceOperand env .f32 operand
  | .float .f64=>realSourceOperand env .f64 operand
  | _=>typedSourceOperand env type operand

noncomputable def decodeSetpOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  let (comparison,combine,type)←match opcodeTokens opcode with
    | ["setp",comparison,type]=>pure (comparison,none,type)
    | ["setp",comparison,combine,type]=>pure (comparison,some combine,type)
    | _=>throw "unsupported setp qualifiers"
  let (dst,a,b,extra)←match combine,operands with
    | none,[dst,a,b]=>pure (dst,a,b,none)
    | some _,[dst,a,b,c]=>pure (dst,a,b,some c)
    | _,_=>throw "setp operand count does not match its predicate combination"
  let type←sourceScalarType type
  let comparison←sourceComparison comparison
  let (dst,other)←comparisonDestination env dst
  let combined←match combine,extra with
    | none,none=>pure none
    | some name,some operand=>do pure (some (←sourcePredicateBinary name,←predicateOperand env operand))
    | _,_=>throw "setp predicate combination is incomplete"
  let result:=ScalarOpcode.compare comparison type dst other
    (←comparisonSource env type a) (←comparisonSource env type b) combined
  match foundationScalarReason 0 result with
  | none=>pure (.scalar result)
  | some reason=>throw reason

noncomputable def decodeSelpOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  let type←match opcodeTokens opcode with
    | ["selp",type]=>sourceScalarType type
    | _=>throw "unsupported selp qualifiers"
  match operands with
  | [dst,a,b,predicate]=>
    let result:=ScalarOpcode.select type (←destinationRegister env (sourceTypeBits type) dst)
      (←comparisonSource env type a) (←comparisonSource env type b) (←predicateOperand env predicate)
    match foundationScalarReason 0 result with
    | none=>pure (.scalar result)
    | some reason=>throw reason
  | _=>throw "selp requires destination, two values and one predicate"
end PTX.Model.Source
