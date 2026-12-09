import Frontend.Matrix
import Common.PTX.Semantics.WgmmaMachine

namespace PTX.Model.Source

def wgmmaShape (token : String) : M WgmmaN :=
  match (List.finRange 32).filter (fun n=>token==s!"m64n{WgmmaN.columns n}k16") with
  | [n]=>pure n
  | _=>throw "unsupported WGMMA shape; dense m64nNk16 with N=8,16,...,256 is required"

def wgmmaImmediateBit (operand : PTX.Syntax.Operand) : M Bool := do
  pure ((←unsignedConstant 1 operand)=1)

def wgmmaImmediateNegate (operand : PTX.Syntax.Operand) : M Bool := do
  match ←integerConstant operand with
  | 1=>pure false | -1=>pure true
  | _=>throw "WGMMA input scale must be immediate +1 or -1"

def wgmmaScaleDOperand (env : OperandEnvironment) :
    PTX.Syntax.Operand → M PTX.Model.Operand
  | .register name | .symbol name=>return .register (←typedRegister env.registers 1 name)
  | value@(.literal _)=>return .immediate (.predicate (←wgmmaImmediateBit value))
  | _=>throw "WGMMA scale-d requires a predicate register or literal 0/1"

/-- Operand counts distinguish the register-A and shared-descriptor-A forms.
No transpose or scale operand is dropped or supplied by a default. -/
def decodeWgmmaOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  match opcodeTokens opcode,operands with
  | ["wgmma","fence","sync","aligned"],[]=>pure .wgmmaFence
  | ["wgmma","commit_group","sync","aligned"],[]=>pure (.asyncCommit .wgmma)
  | ["wgmma","wait_group","sync","aligned"],[pending]=>
    pure (.asyncWait ⟨.wgmma,←unsignedConstant 3 pending,.full⟩)
  | ["wgmma","mma_async","sync","aligned",shape,"f32",atype,btype],operands=>
    let n ←wgmmaShape shape
    let format ←matrixHalfFormat atype
    unless atype=btype do throw "mixed WGMMA multiplicand formats are unsupported"
    let (d,a,b,scaleD,scaleA,scaleB,transposeB) ←match operands with
      | [d,a,b,scaleD,scaleA,scaleB,transposeA,transposeB]=>
        pure (d,WgmmaAOperand.shared (←destinationRegister env 64 a)
          (←wgmmaImmediateBit transposeA),b,scaleD,scaleA,scaleB,transposeB)
      | [d,a,b,scaleD,scaleA,scaleB,transposeB]=>
        pure (d,WgmmaAOperand.registers (←matrixRegisters env 4 a),
          b,scaleD,scaleA,scaleB,transposeB)
      | _=>throw "WGMMA register-A needs seven operands; descriptor-A needs eight"
    let destination ←matrixRegisters env n.accumulators d
    unless ((List.finRange n.accumulators).map destination).Nodup do
      throw "WGMMA result tuple must contain distinct registers"
    return .wgmma ⟨n,format,destination,a,←destinationRegister env 64 b,
      ←wgmmaImmediateBit transposeB,←wgmmaScaleDOperand env scaleD,
      ←wgmmaImmediateNegate scaleA,←wgmmaImmediateNegate scaleB⟩
  | _,_=>throw "unsupported WGMMA opcode, qualifiers or operand count"

end PTX.Model.Source
