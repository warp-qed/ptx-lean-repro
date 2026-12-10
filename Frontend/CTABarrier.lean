import Frontend.Bulk
import Common.PTX.Execution.Unified

namespace PTX.Model.Source

def fullCTABarrierAligned (opcode : String) : M Bool :=
  match opcodeTokens opcode with
  | ["bar","sync"] | ["bar","cta","sync"]=>pure true
  | ["barrier","sync"] | ["barrier","cta","sync"]=>pure false
  | ["barrier","sync","aligned"] | ["barrier","cta","sync","aligned"]=>pure true
  | _=>throw "unsupported CTA barrier spelling; full-CTA sync only"

def barrierResourceOperand (env : OperandEnvironment) : PTX.Syntax.Operand → M PTX.Model.Operand
  | value@(.literal _)=>do
      let resource←unsignedConstant 32 value
      unless resource<16 do throw "CTA barrier resource must be in 0..15"
      pure (.immediate (.bits 32 (BitVec.ofNat 32 resource)))
  | value@(.register _) | value@(.symbol _)=>bitOperand env 32 value
  | _=>throw "CTA barrier resource must be a u32 register or immediate"

def barrierCountOperand (env : OperandEnvironment) : PTX.Syntax.Operand → M PTX.Model.Operand
  | value@(.literal _)=>do
      let count←unsignedConstant 32 value
      unless 0<count ∧ count%32=0 do
        throw "CTA barrier count must be a positive multiple of 32"
      pure (.immediate (.bits 32 (BitVec.ofNat 32 count)))
  | value@(.register _) | value@(.symbol _)=>bitOperand env 32 value
  | _=>throw "CTA barrier count must be a u32 register or immediate"

def decodeFullCTABarrierOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  let aligned←fullCTABarrierAligned opcode
  match operands with
  | [resource]=>return .barrier ⟨.sync,←barrierResourceOperand env resource,none,aligned⟩
  | [resource,count]=>
      return .barrier ⟨.sync,←barrierResourceOperand env resource,
        some (←barrierCountOperand env count),aligned⟩
  | _=>throw "CTA barrier expects one or two operands"

end PTX.Model.Source
