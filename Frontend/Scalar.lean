import Frontend.Bulk

namespace PTX.Model.Source

def sourceScalarType : String → M ScalarType
  | "pred" => pure .pred
  | "b8" => pure (.raw .w8) | "b16" => pure (.raw .w16)
  | "b32" => pure (.raw .w32) | "b64" => pure (.raw .w64) | "b128" => pure (.raw .w128)
  | "u8" => pure (.unsigned .w8) | "u16" => pure (.unsigned .w16)
  | "u32" => pure (.unsigned .w32) | "u64" => pure (.unsigned .w64)
  | "s8" => pure (.signed .w8) | "s16" => pure (.signed .w16)
  | "s32" => pure (.signed .w32) | "s64" => pure (.signed .w64)
  | "f16" => pure (.float .f16) | "bf16" => pure (.float .bf16)
  | "f32" => pure (.float .f32) | "f64" => pure (.float .f64)
  | token => throw s!"unsupported scalar type {token}"

def sourceTypeBits : ScalarType → Nat
  | .pred => 1
  | .raw w | .unsigned w | .signed w => w.bits
  | .float f => 8*f.bytes

def sourceIntegerType (token : String) : M (Bool × IntegerWidth) := do
  match ← sourceScalarType token with
  | .signed .w16 => pure (true,.w16) | .signed .w32 => pure (true,.w32)
  | .signed .w64 => pure (true,.w64)
  | .unsigned .w16 => pure (false,.w16) | .unsigned .w32 => pure (false,.w32)
  | .unsigned .w64 => pure (false,.w64)
  | _ => throw "integer arithmetic requires signed/unsigned 16, 32 or 64 bits"

/-- PTX ISA 9.4 logic/shift types. Counts always use a 32-bit operand;
left shift accepts raw bit types, and right shift also accepts signed/unsigned. -/
def sourceBitWidth (token : String) : M IntegerWidth := do
  match ← sourceScalarType token with
  | .raw .w16=>pure .w16 | .raw .w32=>pure .w32 | .raw .w64=>pure .w64
  | _=>throw "bitwise operation requires .b16, .b32 or .b64"

def sourceShiftType (left : Bool) (token : String) : M (Bool × IntegerWidth) := do
  if left then return (false,← sourceBitWidth token)
  match ← sourceScalarType token with
  | .raw .w16 | .unsigned .w16=>pure (false,.w16)
  | .raw .w32 | .unsigned .w32=>pure (false,.w32)
  | .raw .w64 | .unsigned .w64=>pure (false,.w64)
  | .signed .w16=>pure (true,.w16)
  | .signed .w32=>pure (true,.w32)
  | .signed .w64=>pure (true,.w64)
  | _=>throw "right shift requires supported raw/signed/unsigned type"

def destinationRegister (env : OperandEnvironment) (width : Nat) :
    PTX.Syntax.Operand → M Register
  | .register name | .symbol name => typedRegister env.registers width name
  | _ => throw "declared destination register required"

def sourceSpecialRegister : String → Option (SpecialRegister × Nat)
  | "%tid.x" => some (.tidX,32) | "%tid.y" => some (.tidY,32)
  | "%tid.z" => some (.tidZ,32) | "%ntid.x" => some (.ntidX,32)
  | "%ntid.y" => some (.ntidY,32) | "%ntid.z" => some (.ntidZ,32)
  | "%ctaid.x" => some (.ctaidX,32) | "%ctaid.y" => some (.ctaidY,32)
  | "%ctaid.z" => some (.ctaidZ,32) | "%nctaid.x" => some (.nctaidX,32)
  | "%nctaid.y" => some (.nctaidY,32) | "%nctaid.z" => some (.nctaidZ,32)
  | "%laneid" => some (.laneId,32) | "%warpid" => some (.warpId,32)
  | "%nwarpid" => some (.nwarpId,32) | "%gridid" => some (.gridId,64)
  | _ => none

/-- Special-register reads remain explicit common operands, including volatile
warp-id samples; they are never folded to a guessed launch constant. -/
def moveSource (env : OperandEnvironment) (type : ScalarType) :
    PTX.Syntax.Operand → M PTX.Model.Operand
  | .register name =>
      match sourceSpecialRegister name with
      | some (special,width) =>
          match type with
          | .raw w | .unsigned w | .signed w =>
              if w.bits = width then pure (.special special)
              else throw "special-register move width mismatch"
          | _ => throw "special-register move requires compatible integer/bit type"
      | none => return .register (← typedRegister env.registers (sourceTypeBits type) name)
  | .symbol name => do
      if !(regMatches env.registers 0 name.toList).isEmpty then
        return .register (← typedRegister env.registers (sourceTypeBits type) name)
      match type with
      | .raw w | .unsigned w | .signed w =>
          match ← addressBase env (.symbol name) with
          | .immediate (.bits actual value) =>
              if actual = w.bits then pure (.immediate (.bits actual value))
              else throw "symbol address move width mismatch"
          | _ => throw "symbol address expected"
      | _ => throw "symbol address move requires integer/bit type"
  | literal@(.literal _) =>
      match type with
      | .raw w | .unsigned w | .signed w => bitOperand env w.bits literal
      | _ => throw "floating/predicate move literals require their dedicated decoder"
  | _ => throw "unsupported scalar move operand"

/-- Until floating literal decoding is added, floating source operands must
be declared registers. Integer immediates are not silently reinterpreted as
floating constants (PTX ISA §9.4, operand type compatibility). -/
def typedSourceOperand (env : OperandEnvironment) (type : ScalarType)
    (operand : PTX.Syntax.Operand) : M PTX.Model.Operand :=
  match type,operand with
  | .float _,.register name | .float _,.symbol name =>
      return .register (← typedRegister env.registers (sourceTypeBits type) name)
  | .float _,_ => throw "floating immediate decoding not implemented"
  | _,_ => bitOperand env (sourceTypeBits type) operand

def sourceComparison : String → M IntegerComparison
  | "eq" => pure .eq | "ne" => pure .ne | "lt" => pure .lt
  | "le" => pure .le | "gt" => pure .gt | "ge" => pure .ge
  | name => throw s!"unsupported comparison {name}"

def comparisonDestination (env : OperandEnvironment) :
    PTX.Syntax.Operand → M (Register × Option Register)
  | .pair [first,.sink] => return (← destinationRegister env 1 first,none)
  | .pair [first,last] => do
      let first ← destinationRegister env 1 first
      let last ← destinationRegister env 1 last
      if first = last then throw "comparison destinations must be distinct"
      pure (first,some last)
  | first => return (← destinationRegister env 1 first,none)

def integerBinaryName : String → M IntegerBinary
  | "add" => pure .add | "sub" => pure .sub | "min" => pure .min
  | "max" => pure .max | "div" => pure .div | "rem" => pure .rem
  | name => throw s!"unsupported integer binary operation {name}"

/-- Entry-only scalar forms: ret exits the thread only in an entry context.
A device-function caller/return stack is not silently replaced by exit. -/
def decodeEntryScalarOpcode (env : OperandEnvironment) (labels : List (String × Nat))
    (opcode : String) (operands : List PTX.Syntax.Operand) : M Opcode := do
  let tokens := opcodeTokens opcode
  match tokens,operands with
  | ["exit"],[] | ["ret"],[] => pure (.scalar .exit)
  | ["bra"],[.symbol name] =>
      match labels.filter (fun label => label.1 == name) with
      | [(_,pc)] => pure (.scalar (.branch pc))
      | _ => throw s!"undefined or ambiguous branch label {name}"
  | ["mov",ty],[dst,source] =>
      let type ← sourceScalarType ty
      if type = .float .f16 ∨ type = .float .bf16 then
        throw "half-precision mov uses raw .b16, not a floating instruction type"
      unless sourceTypeBits type = 1 ∨ sourceTypeBits type = 16 ∨
          sourceTypeBits type = 32 ∨ sourceTypeBits type = 64 do
        throw "unsupported plain move width"
      return .scalar (.move type (← destinationRegister env (sourceTypeBits type) dst)
        (← moveSource env type source))
  | [operation,ty],[dst,source] =>
      if operation="not" then
        let width←sourceBitWidth ty
        return .scalar (.integerUnary .bitNot width
          (←destinationRegister env width.bits dst) (←bitOperand env width.bits source))
      unless operation="neg" ∨ operation="abs" do throw "unsupported integer unary operation"
      let (signed,width)←sourceIntegerType ty
      unless signed do throw "integer neg/abs requires a signed instruction type"
      return .scalar (.integerUnary (if operation="neg" then .neg else .abs) width
        (←destinationRegister env width.bits dst) (←bitOperand env width.bits source))
  | ["mul",part,ty],[dst,a,b] =>
      let (signed,width) ← sourceIntegerType ty
      let part ← match part with
        | "lo" => pure ProductPart.low | "hi" => pure ProductPart.high
        | "wide" => pure ProductPart.wide | _ => throw "unsupported multiplication part"
      if part = .wide ∧ width = .w64 then throw "mul.wide supports 16/32-bit sources"
      return .scalar (.product part signed width
        (← destinationRegister env (MachineState.productWidth part width.bits) dst)
        (← bitOperand env width.bits a) (← bitOperand env width.bits b))
  | ["setp",comparison,ty],[dst,a,b] =>
      let type ← sourceScalarType ty
      match type with
      | .pred | .raw .w8 | .raw .w128 | .unsigned .w8 | .signed .w8 =>
          throw "unsupported setp type"
      | .raw _ =>
          unless comparison = "eq" ∨ comparison = "ne" do
            throw "raw setp type supports eq/ne only"
      | _ => pure ()
      let (dst,other) ← comparisonDestination env dst
      return .scalar (.compare (← sourceComparison comparison) type dst other
        (← typedSourceOperand env type a) (← typedSourceOperand env type b) none)
  | [operation,ty],[dst,a,b] =>
      if operation="and" ∨ operation="or" ∨ operation="xor" then
        let width ← sourceBitWidth ty
        let op := if operation="and" then IntegerBinary.bitAnd
          else if operation="or" then .bitOr else .bitXor
        return .scalar (.integerBinary op false width
          (← destinationRegister env width.bits dst)
          (← bitOperand env width.bits a) (← bitOperand env width.bits b))
      if operation="shl" ∨ operation="shr" then
        let left := operation=="shl"
        let (signed,width) ← sourceShiftType left ty
        return .scalar (.shift left signed width
          (← destinationRegister env width.bits dst)
          (← bitOperand env width.bits a) (← bitOperand env 32 b))
      let (signed,width) ← sourceIntegerType ty
      return .scalar (.integerBinary (← integerBinaryName operation) signed width
        (← destinationRegister env width.bits dst)
        (← bitOperand env width.bits a) (← bitOperand env width.bits b))
  | _,_ => throw s!"unsupported entry scalar form {opcode}"

end PTX.Model.Source
