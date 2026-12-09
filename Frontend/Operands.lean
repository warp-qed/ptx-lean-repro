import Frontend.Lexical
import Common.PTX.Semantics.Memory

namespace PTX.Model.Source

/-- Relocation facts are addresses fixed by the launch/ABI, never observed
payloads. Full module/entry ABI validation must supply and validate this table. -/
structure AddressSymbol where
  name : String
  width : Nat
  value : BitVec 64

structure OperandEnvironment where
  registers : List RegClass
  symbols : List AddressSymbol := []

def integerConstant : PTX.Syntax.Operand → M Int
  | .literal text => do
      match ← literal text with
      | .integer value => pure value
      | _ => throw "integer constant required"
  | _ => throw "integer constant operand required"

def unsignedConstant (width : Nat) (operand : PTX.Syntax.Operand) : M Nat := do
  let value ← integerConstant operand
  unless 0 ≤ value ∧ value < (2^width : Nat) do
    throw s!"constant must fit unsigned {width} bits"
  pure value.toNat

def predicateOperand (env : OperandEnvironment) : PTX.Syntax.Operand → M PredicateOperand
  | .register name | .symbol name => do return ⟨← typedRegister env.registers 1 name,false⟩
  | .negate (.register name) | .negate (.symbol name) =>
      do return ⟨← typedRegister env.registers 1 name,true⟩
  | _ => throw "predicate register required"

def bitOperand (env : OperandEnvironment) (width : Nat) :
    PTX.Syntax.Operand → M PTX.Model.Operand
  | .register name | .symbol name =>
      do return .register (← typedRegister env.registers width name)
  | value@(.literal _) => do
      let integer ← integerConstant value
      pure (.immediate (.bits width (BitVec.ofInt width integer)))
  | _ => throw "bit operand requires declared register or integer literal"

def addressBase (env : OperandEnvironment) : PTX.Syntax.Operand → M PTX.Model.Operand
  | .register name => do
      let (width,id) ← regInfo env.registers name
      unless width = 32 ∨ width = 64 do throw "address register must have width 32 or 64"
      pure (.register id)
  | .symbol name => do
      if !(regMatches env.registers 0 name.toList).isEmpty then
        let (width,id) ← regInfo env.registers name
        unless width = 32 ∨ width = 64 do throw "address register must have width 32 or 64"
        return .register id
      match env.symbols.filter (fun symbol => symbol.name == name) with
      | [symbol] =>
          if (symbol.width = 32 ∨ symbol.width = 64) ∧
              symbol.value.toNat < 2^symbol.width then
            pure (.immediate (.bits symbol.width (symbol.value.setWidth symbol.width)))
          else throw "address symbol width/value must fit 32 or 64 bits"
      | _ => throw s!"unresolved or ambiguous address symbol {name}"
  | value@(.literal _) => do
      let integer ← integerConstant value
      unless 0 ≤ integer ∧ integer < (2^64 : Nat) do throw "address literal outside 64 bits"
      pure (.immediate (.bits 64 (BitVec.ofInt 64 integer)))
  | _ => throw "unsupported address base"

def addressContents (env : OperandEnvironment) :
    PTX.Syntax.Operand → M MemoryOperand
  | .offset sign base offset => do
      let value ← integerConstant offset
      let displacement ← match sign with
        | "+" => pure value
        | "-" => pure (-value)
        | _ => throw "address offset sign must be + or -"
      unless -(2^31 : Int) ≤ displacement ∧ displacement < (2^31 : Nat) do
        throw "address offset outside signed 32 bits"
      return ⟨← addressBase env base,BitVec.ofInt 32 displacement⟩
  | base => do return ⟨← addressBase env base,0⟩

def memoryOperand (env : OperandEnvironment) : PTX.Syntax.Operand → M MemoryOperand
  | .address [base] => addressContents env base
  | _ => throw "one bracketed address required"

end PTX.Model.Source
