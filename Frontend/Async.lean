import Frontend.Operands
import Common.PTX.Execution.Unified

namespace PTX.Model.Source

/-- A partial source decoder. Exact accepted spelling/operand forms below map
to the common machine; every other form is an explicit error. Module/entry
ABI and target validation are separate, unfinished obligations. -/
def decodeCopyExtent (env : OperandEnvironment) (size : CopySize)
    (args : List PTX.Syntax.Operand) : M CopySourceExtent := do
  match args with
  | [] => pure .full
  | [arg] =>
      match arg with
      | .register name | .symbol name =>
          let width ← regWidth env.registers name
          if width = 1 then return .ignore (← predicateOperand env arg)
          else return .bytes (← bitOperand env 32 arg)
      | .negate _ => return .ignore (← predicateOperand env arg)
      | .literal _ =>
          let n ← unsignedConstant 32 arg
          unless n ≤ size.bytes do throw "cp.async source extent exceeds copy size"
          return .bytes (.immediate (.bits 32 (BitVec.ofNat 32 n)))
      | _ => throw "unsupported cp.async source extent"
  | _ => throw "unexpected cp.async operands"

def decodeCpAsync (env : OperandEnvironment) (cache : CopyCache)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  match operands with
  | destination :: source :: sizeArg :: rest =>
      let size ← match ← unsignedConstant 32 sizeArg with
        | 4 => pure CopySize.b4
        | 8 => pure CopySize.b8
        | 16 => pure CopySize.b16
        | _ => throw "cp.async size must be 4, 8 or 16"
      if cache = .global ∧ size ≠ .b16 then throw "cp.async.cg requires size 16"
      return .cpAsync ⟨size,cache,← memoryOperand env source,
        ← memoryOperand env destination,← decodeCopyExtent env size rest⟩
  | _ => throw "cp.async expects destination, source and constant size"

/-- No wait form completes a different family; .read is kept only for bulk. -/
def decodeGroupControl (opcode : String) (operands : List PTX.Syntax.Operand) : M Opcode := do
  match opcode,operands with
  | "cp.async.commit_group",[] => pure (.asyncCommit .copy)
  | "cp.async.wait_all",[] => pure .copyWaitAll
  | "cp.async.wait_group",[n] =>
      return .asyncWait ⟨.copy,← unsignedConstant 32 n,.full⟩
  | "cp.async.bulk.commit_group",[] => pure (.asyncCommit .bulkCopy)
  | "cp.async.bulk.wait_group",[n] =>
      return .asyncWait ⟨.bulkCopy,← unsignedConstant 32 n,.full⟩
  | "cp.async.bulk.wait_group.read",[n] =>
      return .asyncWait ⟨.bulkCopy,← unsignedConstant 32 n,.read⟩
  | _,_ => throw s!"unsupported async-group form {opcode}"

def decodeCopyMBarrier (env : OperandEnvironment) (noIncrement : Bool)
    (space : AddressSpace) (operands : List PTX.Syntax.Operand) : M Opcode := do
  match operands with
  | [address] => return .copyMBarrier ⟨space,← memoryOperand env address,noIncrement⟩
  | _ => throw "cp.async.mbarrier.arrive expects one mbarrier address"

def decodeAsyncOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode :=
  match opcode with
  | "cp.async.ca.shared.global" | "cp.async.ca.shared::cta.global" =>
      decodeCpAsync env .all operands
  | "cp.async.cg.shared.global" | "cp.async.cg.shared::cta.global" =>
      decodeCpAsync env .global operands
  | "cp.async.mbarrier.arrive.b64" => decodeCopyMBarrier env false .generic operands
  | "cp.async.mbarrier.arrive.shared.b64"
  | "cp.async.mbarrier.arrive.shared::cta.b64" =>
      decodeCopyMBarrier env false .sharedCTA operands
  | "cp.async.mbarrier.arrive.noinc.b64" => decodeCopyMBarrier env true .generic operands
  | "cp.async.mbarrier.arrive.noinc.shared.b64"
  | "cp.async.mbarrier.arrive.noinc.shared::cta.b64" =>
      decodeCopyMBarrier env true .sharedCTA operands
  | _ => decodeGroupControl opcode operands

def decodeAsyncInstruction (env : OperandEnvironment) :
    PTX.Syntax.Statement → M Instruction
  | .instruction guard opcode operands => do
      let predicate ← guard.mapM fun (name,negate) => do
        return { register := ← typedRegister env.registers 1 name,negate := negate }
      return ⟨predicate,← decodeAsyncOpcode env opcode operands⟩
  | _ => throw "instruction statement required"

end PTX.Model.Source
