import Common.PTX.Semantics.Memory

namespace PTX.Model

inductive AtomicOperator where
  | add | inc | dec | min | max | bitAnd | bitOr | bitXor | exchange | cas
  deriving DecidableEq, Repr

structure ScalarAtomic where
  type : ScalarType
  space : AddressSpace
  attributes : MemoryAttributes
  noFTZ : Bool
  dst : Option Register
  address : MemoryOperand
  argument : Operand
  replacement : Option Operand
  operation : AtomicOperator

/-- PTX 9.4 Table 41, scalar atom forms. Target-SM/version validation is a
separate instruction-form obligation. Packed/vector atomics have separate
per-element semantics and are not accepted by this scalar helper. -/
def scalarAtomicForm (op : AtomicOperator) (type : ScalarType) (noFTZ : Bool) : Bool :=
  match type with
  | .unsigned .w32 => !noFTZ && (op == .add || op == .inc || op == .dec ||
      op == .min || op == .max)
  | .unsigned .w64 => !noFTZ && (op == .add || op == .min || op == .max)
  | .signed .w32 => !noFTZ && (op == .add || op == .min || op == .max)
  | .signed .w64 => !noFTZ && (op == .min || op == .max)
  | .raw .w16 => !noFTZ && op == .cas
  | .raw .w32 | .raw .w64 => !noFTZ &&
      (op == .bitAnd || op == .bitOr || op == .bitXor || op == .exchange || op == .cas)
  | .raw .w128 => !noFTZ && (op == .exchange || op == .cas)
  | .float .f32 => op == .add
  | .float .f64 => !noFTZ && op == .add
  | .float .f16 | .float .bf16 => noFTZ && op == .add
  | _ => false

namespace MachineState

def atomicIntegerResult (op : AtomicOperator) (signed : Bool) {width : Nat}
    (old argument : BitVec width) (replacement : Option (BitVec width)) :
    Except MachineFault (BitVec width) := do
  match op with
  | .add => return old + argument
  | .inc => return if old.toNat ≥ argument.toNat then 0 else old + 1
  | .dec => return if old = 0 ∨ old.toNat > argument.toNat then argument else old - 1
  | .min => return if signed then
      (if old.toInt ≤ argument.toInt then old else argument)
    else (if old.toNat ≤ argument.toNat then old else argument)
  | .max => return if signed then
      (if old.toInt ≤ argument.toInt then argument else old)
    else (if old.toNat ≤ argument.toNat then argument else old)
  | .bitAnd => return old &&& argument
  | .bitOr => return old ||| argument
  | .bitXor => return old ^^^ argument
  | .exchange => return argument
  | .cas =>
      match replacement with
      | some value => return if old = argument then value else old
      | none => throw (.memory "CAS requires a replacement operand")

noncomputable def atomicNewValue (spec : ScalarAtomic)
    (old argument : Scalar) (replacement : Option Scalar) : Except MachineFault Scalar := do
  if !scalarAtomicForm spec.operation spec.type spec.noFTZ then
    throw (.memory "illegal scalar atomic type/operator/qualifier combination")
  if spec.operation != .cas && replacement.isSome then
    throw (.memory "unexpected atomic replacement operand")
  match spec.type with
  | .raw width | .unsigned width | .signed width =>
      let oldBits ← bits width.bits old
      let argBits ← bits width.bits argument
      let replacementBits ← replacement.mapM (bits width.bits)
      let signed := match spec.type with | .signed _ => true | _ => false
      return .bits width.bits (← atomicIntegerResult spec.operation signed
        oldBits argBits replacementBits)
  | .float format =>
      let oldReal ← real format old
      let argReal ← real format argument
      return .real format (oldReal + argReal)
  | .pred => throw .operandType

/-- One RMW event carries its actual read/write byte payloads; the old value
comes from the oracle. Coherence and atomicity are checked globally later. -/
noncomputable def evalAtomic (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : ScalarAtomic) : Except MachineFault MachineState := by
  classical
  exact do
    let raw ← s.memoryPointer geometry thread spec.address
    let old ← (readOracle oracle s.query >>= requireType spec.type).mapError (fun _ => .oracleType)
    let argument ← requireType spec.type (← s.operand geometry thread spec.argument)
    let replacement ← spec.replacement.mapM (s.operand geometry thread)
    let newValue ← atomicNewValue spec old argument replacement
    let oldBytes ← match encodeMemoryValue spec.type old with
      | some value => pure value
      | none => throw .oracleType
    let newBytes ← match encodeMemoryValue spec.type newValue with
      | some value => pure value
      | none => throw .operandType
    let read ← makeMemoryAccess environment (geometry.threadId thread) spec.space raw oldBytes
    let write ← makeMemoryAccess environment (geometry.threadId thread) spec.space raw newBytes
    checkEntryParameterWrite environment (geometry.threadId thread) write.footprint
    match read.footprint.space with
    | .global _ | .shared _ => pure ()
    | _ => throw (.memory "atom requires global or shared state space")
    let operation : MemoryOperation SymbolicByte :=
      { issuer := .gpuThread (geometry.threadId thread)
        kind := .atomic
        attributes := spec.attributes
        read := some read
        write := some write }
    if spec.attributes.proxy != .generic then
      throw (.memory "ordinary atom requires generic proxy")
    if operation.wellFormed then
      let state := (s.emitMemory geometry thread operation).advance
      let state := { state with query := s.query + 1 }
      return match spec.dst with
        | some dst => state.write dst old
        | none => state
    else throw (.memory "illegal atomic semantics or scope")

end MachineState
end PTX.Model
