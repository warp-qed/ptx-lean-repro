import Common.PTX.Syntax.Instruction
import Common.PTX.Events.Event
import Common.Functions

namespace PTX.Model

inductive MachineFault where
  | missingRegister (register : Nat)
  | operandType
  | oracleType
  | memory (reason : String)
  | invalidPC (pc : Nat)
  deriving DecidableEq, Repr

inductive MachineStatus where
  | running | exited | fault (reason : MachineFault)
  deriving DecidableEq, Repr

structure MachineState where
  pc : Nat := 0
  registers : Register → Option Scalar := fun _ => none
  query : Nat := 0
  instruction : Nat := 1
  events : List (Event SymbolicByte) := []
  status : MachineStatus := .running
  integer16Backing : Register → Option (BitVec 32) := fun _=>none

abbrev Oracle := Nat → OracleValue

namespace MachineState

def readOracle (oracle : Oracle) (query : Nat) : Except MachineFault Scalar :=
  match oracle query with
  | .scalar value => .ok value
  | _ => .error .oracleType

def readEventOrder (oracle : Oracle) (query size : Nat) :
    Except MachineFault (EventOrder size) :=
  match oracle query with
  | .permutation actual order =>
      if h : actual = size then .ok (cast (congrArg EventOrder h) order)
      else .error .oracleType
  | _ => .error .oracleType

def initial (geometry : LaunchGeometry) (thread : ThreadCoord geometry) : MachineState :=
  { events := [{ origin := .program ⟨geometry.threadId thread, 0, 0, 0⟩
                 kind := .threadStart }] }

def advance (s : MachineState) : MachineState :=
  { s with pc := s.pc + 1, instruction := s.instruction + 1 }

/-- Logical register writes erase stale physical precision. A known-empty
backing is retained as-is, preserving the ordinary 32/64-bit execution path. -/
def write (s : MachineState) (dst : Register) (value : Scalar) : MachineState :=
  let cleared:=match s.integer16Backing dst with
    | none=>s.integer16Backing
    | some _=>put s.integer16Backing dst none
  let backing:=match value with
    | .bits 16 bits=>put cleared dst (some (bits.setWidth 32))
    | _=>cleared
  { s with registers := put s.registers dst (some value),integer16Backing:=backing }

/-- A retained physical word and its logical low half are written together.
This does not create an event, query an Oracle or change instruction order. -/
def writeInteger16 (s : MachineState) (dst : Register) (word : BitVec 32) : MachineState :=
  { s.write dst (.bits 16 (word.setWidth 16)) with
    integer16Backing:=put s.integer16Backing dst (some word) }

/-- Explicit typed transfers establish a canonical 16-bit input boundary.
Symbolic half-real fragments retain their existing representation. -/
def canonicalInteger16Word (type : ScalarType) (value : Scalar) : Option (BitVec 32) :=
  match type,value with
  | .signed .w16,.bits 16 bits=>some (bits.signExtend 32)
  | .raw .w16,.bits 16 bits | .unsigned .w16,.bits 16 bits=>some (bits.setWidth 32)
  | _,_=>none

def writeMemoryValue (s : MachineState) (type : ScalarType) (dst : Register)
    (value : Scalar) : MachineState :=
  let written:=s.write dst value
  match canonicalInteger16Word type value with
  | none=>written
  | some word=>{written with integer16Backing:=put s.integer16Backing dst (some word)}

theorem writeMemoryValue_frame (s : MachineState) (type : ScalarType)
    (dst : Register) (value : Scalar) :
    (s.writeMemoryValue type dst value).pc=s.pc ∧
    (s.writeMemoryValue type dst value).instruction=s.instruction ∧
    (s.writeMemoryValue type dst value).status=s.status ∧
    (s.writeMemoryValue type dst value).query=s.query ∧
    (s.writeMemoryValue type dst value).events=s.events ∧
    (s.writeMemoryValue type dst value).registers=put s.registers dst (some value) := by
  unfold writeMemoryValue
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem writeMemoryValue_pc (s : MachineState) (type : ScalarType)
    (dst : Register) (value : Scalar) : (s.writeMemoryValue type dst value).pc=s.pc :=
  (writeMemoryValue_frame s type dst value).1
@[simp] theorem writeMemoryValue_instruction (s : MachineState) (type : ScalarType)
    (dst : Register) (value : Scalar) : (s.writeMemoryValue type dst value).instruction=s.instruction :=
  (writeMemoryValue_frame s type dst value).2.1
@[simp] theorem writeMemoryValue_status (s : MachineState) (type : ScalarType)
    (dst : Register) (value : Scalar) : (s.writeMemoryValue type dst value).status=s.status :=
  (writeMemoryValue_frame s type dst value).2.2.1
@[simp] theorem writeMemoryValue_query (s : MachineState) (type : ScalarType)
    (dst : Register) (value : Scalar) : (s.writeMemoryValue type dst value).query=s.query :=
  (writeMemoryValue_frame s type dst value).2.2.2.1
@[simp] theorem writeMemoryValue_events (s : MachineState) (type : ScalarType)
    (dst : Register) (value : Scalar) : (s.writeMemoryValue type dst value).events=s.events :=
  (writeMemoryValue_frame s type dst value).2.2.2.2.1
@[simp] theorem writeMemoryValue_registers (s : MachineState) (type : ScalarType)
    (dst : Register) (value : Scalar) : (s.writeMemoryValue type dst value).registers=
      put s.registers dst (some value) :=
  (writeMemoryValue_frame s type dst value).2.2.2.2.2

def operand (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) : Operand → Except MachineFault Scalar
  | .register r =>
      match s.registers r with
      | some value => .ok value
      | none => .error (.missingRegister r)
  | .immediate value => .ok value
  | .special register =>
      match specialRegisterValue geometry thread register with
      | some value => .ok value
      | none => .error (.memory "hardware placement special register requires oracle-aware mov/cvt")

def predicate (s : MachineState) (p : PredicateOperand) : Except MachineFault Bool :=
  match s.registers p.register with
  | some (.predicate value) => .ok (if p.negate then !value else value)
  | some _ => .error .operandType
  | none => .error (.missingRegister p.register)

def bits (width : Nat) : Scalar → Except MachineFault (BitVec width)
  | .bits n value => if h : n = width then .ok (value.cast h) else .error .operandType
  | _ => .error .operandType

/-- Physical backing is read only after the nominal operand has passed
its original 16-bit type check. Immediates have canonical signed/unsigned
extension. A launch profile is fixed across every thread and iteration. -/
def integer16Word (s : MachineState) (source : Operand) (value : Scalar)
    (signed : Bool) : Except MachineFault (BitVec 32) := do
  let logical←bits 16 value
  let canonical:=if signed then logical.signExtend 32 else logical.setWidth 32
  match source with
  | .register register=>return (s.integer16Backing register).getD canonical
  | _=>return canonical

/-- An arithmetic input mask is independent of result precision. Type
checking is still performed on the nominal16bit value. A masked register
uses that nominal value,not a possibly unrelated physical backing field. -/
def integer16ArithmeticWord (s : MachineState) (source : Operand) (value : Scalar)
    (signed mask : Bool) : Except MachineFault (BitVec 32) := do
  if mask then
    let logical←bits 16 value
    return if signed then logical.signExtend 32 else logical.setWidth 32
  else s.integer16Word source value signed


def integer16Type : ScalarType → Bool
  | .raw .w16 | .unsigned .w16 | .signed .w16=>true
  | _=>false
def integer16Signed : ScalarType → Bool
  | .signed .w16=>true
  | _=>false

/-- Move/select writeback may preserve backing only for an actual integer
word. Symbolic half fragments stay on their existing typed representation. -/
def writeInputValue (s : MachineState) (source : Operand) (type : ScalarType)
    (dst : Register) (value : Scalar) (retain : Bool) : Except MachineFault MachineState := do
  if integer16Type type then
    match value with
    | .bits 16 _=>
        if retain then
          let word←s.integer16Word source value (integer16Signed type)
          return s.writeInteger16 dst word
        else return s.writeMemoryValue type dst value
    | _=>return s.writeMemoryValue type dst value
  else return s.writeMemoryValue type dst value

def writeIntegerResult (s : MachineState) (signed : Bool) {width : Nat}
    (dst : Register) (value : BitVec width) : MachineState :=
  if width=16 then
    s.writeMemoryValue (if signed then .signed .w16 else .raw .w16) dst (.bits width value)
  else s.write dst (.bits width value)

/-- The shift count retains the instruction's declared16bit clamp even
when additional physical bits are available to the operation. -/
def integerShift16Retained (left signed : Bool) (value : BitVec 32)
    (count : BitVec 32) : BitVec 32 :=
  integerShift left signed value (BitVec.ofNat 32 (min count.toNat 16))

/-- Both declared-count and full32-bit promoted shifts are represented.
No dynamic Oracle choice or new consistency predicate is introduced. -/
def integerShift16Promoted (physicalCount left signed : Bool) (value count : BitVec 32) :
    BitVec 32 :=
  if physicalCount then integerShift left signed value count
  else integerShift16Retained left signed value count

/-- The high-product bit position remains the instruction's declared16;
retained precision does not reinterpret mul.hi.u16 as mul.hi.u32. -/
def product16Retained (part : ProductPart) (signed : Bool)
    (a b : BitVec 32) : BitVec 32 :=
  match part with
  | .low | .wide=>a*b
  | .high=>(integerWideProduct signed a b).extractLsb' 16 32

def real (format : FloatFormat) : Scalar → Except MachineFault ℝ
  | .real f value => if f = format then .ok value else .error .operandType
  | .bits width value =>
      if width = 8 * format.bytes ∧ value = 0 then .ok 0 else .error .operandType
  | _ => .error .operandType

def requireType (type : ScalarType) (value : Scalar) : Except MachineFault Scalar :=
  if type.accepts value then .ok value else .error .operandType

/-- Typed register transfers preserve the actual source representation.
Bit copying is independent of any later floating numeric interpretation. -/
def requireTransferType (type : ScalarType) (value : Scalar) : Except MachineFault Scalar :=
  if type.acceptsRegister value then .ok value else .error .operandType

/-- Ordinary raw loads copy same-width symbolic reals. Numeric and atomic
reads continue to use requireType, never this transfer-only check. -/
def requireLoadType (type : ScalarType) (value : Scalar) : Except MachineFault Scalar :=
  match type with
  | .raw _ => requireTransferType type value
  | _ => requireType type value

/-- A bit-sized move copies a width-matched symbolic float without
interpreting its bits numerically. Integer instruction types retain their
existing checks. Packed half words follow the existing raw-value rules. -/
def moveTypeAccepts (type : ScalarType) (value : Scalar) : Prop :=
  match type,value with
  | .raw width,.real format _ => width.bytes=format.bytes
  | _,_ => type.acceptsRegister value

instance (type : ScalarType) (value : Scalar) : Decidable (moveTypeAccepts type value) := by
  cases type <;> cases value <;> simp only [moveTypeAccepts] <;> infer_instance

def requireMoveType (type : ScalarType) (value : Scalar) : Except MachineFault Scalar :=
  if moveTypeAccepts type value then .ok value else .error .operandType

def chooseInteger (s : MachineState) (oracle : Oracle) {width : Nat} :
    IntegerOutcome width → Except MachineFault (BitVec width × MachineState)
  | .value value => .ok (value, s)
  | .unspecified =>
      match readOracle oracle s.query >>= bits width with
      | .ok value => .ok (value, { s with query := s.query + 1 })
      | .error _ => .error .oracleType

def productWidth (part : ProductPart) (width : Nat) : Nat :=
  match part with | .wide => 2*width | _ => width

def productBits (part : ProductPart) (signed : Bool) {width : Nat}
    (a b : BitVec width) : BitVec (productWidth part width) :=
  match part with
  | .low => a*b
  | .high => integerHighProduct signed a b
  | .wide => integerWideProduct signed a b

noncomputable def saturateReal (mode : FloatMode) (value : ℝ) : ℝ :=
  if mode.saturate then max 0 (min 1 value) else value


/-- Stable geometric registers are pure. Hardware warp placement/identifier
capacity is externally sampled, recorded and checked by PlacementRules on the
same execution graph. Sampling does not add a memory synchronization edge. -/
def readMoveOperand (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (operand : Operand) :
    Except MachineFault (Scalar × MachineState) := do
  let external := match operand with
    | .special .warpId => some PlacementRegister.warpId
    | .special .nwarpId => some PlacementRegister.nwarpId
    | _ => none
  match external with
  | none => return (← s.operand geometry thread operand,s)
  | some register =>
      let value ← (readOracle oracle s.query >>= bits 32).mapError (fun _ => .oracleType)
      let event : Event SymbolicByte :=
        ⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
          .placementRead ⟨register,value⟩⟩
      return (.bits 32 value,{s with query := s.query+1,events := s.events ++ [event]})


/-- Scalar backend only. It is embedded in the unified instruction machine
after memory/collective opcodes and instruction-form validation are added. -/
noncomputable def evalScalar (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (oracle : Oracle) (opcode : ScalarOpcode) : Except MachineFault MachineState := do
  let next := s.advance
  match opcode with
  | .move type dst source =>
      let (value,state) ← s.readMoveOperand geometry thread oracle source
      let value ← requireMoveType type value
      state.advance.writeInputValue source type dst value (profile.retainInteger16 s.pc)
  | .integerConvert conversion dst source =>
      let (value,state) ← s.readMoveOperand geometry thread oracle source
      let bitsValue ← bits conversion.sourceWidth.bits value
      let type:=if conversion.destinationSigned then .signed conversion.destinationWidth
        else .unsigned conversion.destinationWidth
      return state.advance.writeMemoryValue type dst (.bits conversion.destinationWidth.bits
        (conversion.apply bitsValue))
  | .integerBinary op signed width dst a b =>
      if width=.w16 && profile.retainInteger16 s.pc then
        let av←s.integer16ArithmeticWord a (←s.operand geometry thread a) signed (profile.maskInteger16Input s.pc 0)
        let bv←s.integer16ArithmeticWord b (←s.operand geometry thread b) signed (profile.maskInteger16Input s.pc 1)
        let (value,state)←next.chooseInteger oracle (integerBinary profile op signed av bv)
        return state.writeInteger16 dst (profile.integer16Result s.pc signed value)
      else
        let av ← bits width.bits (← s.operand geometry thread a)
        let bv ← bits width.bits (← s.operand geometry thread b)
        let (value, state) ← next.chooseInteger oracle (integerBinary profile op signed av bv)
        return state.writeIntegerResult signed dst value
  | .integerUnary op width dst source =>
      let signed:=op != .bitNot
      if width=.w16 && profile.retainInteger16 s.pc then
        let value←s.integer16ArithmeticWord source (←s.operand geometry thread source) signed (profile.maskInteger16Input s.pc 0)
        return next.writeInteger16 dst (profile.integer16Result s.pc signed (integerUnary op value))
      else
        let value ← bits width.bits (← s.operand geometry thread source)
        return next.writeIntegerResult signed dst (integerUnary op value)
  | .shift left signed width dst a count =>
      if width=.w16 && profile.retainInteger16 s.pc then
        let av←s.integer16ArithmeticWord a (←s.operand geometry thread a) signed (profile.maskInteger16Input s.pc 0)
        let cv ← bits 32 (← s.operand geometry thread count)
        return next.writeInteger16 dst (profile.integer16Result s.pc signed
          (integerShift16Promoted (profile.integer16Execution s.pc).physicalShiftCount left signed av cv))
      else
        let av ← bits width.bits (← s.operand geometry thread a)
        let cv ← bits 32 (← s.operand geometry thread count)
        return next.writeIntegerResult signed dst (integerShift left signed av cv)
  | .product part signed width dst a b =>
      if width=.w16 && profile.retainInteger16 s.pc then
        let av←s.integer16ArithmeticWord a (←s.operand geometry thread a) signed (profile.maskInteger16Input s.pc 0)
        let bv←s.integer16ArithmeticWord b (←s.operand geometry thread b) signed (profile.maskInteger16Input s.pc 1)
        let value:=product16Retained part signed av bv
        match part with
        | .wide=>return next.write dst (.bits 32 value)
        | _=>return next.writeInteger16 dst (profile.integer16Result s.pc signed value)
      else
        let av ← bits width.bits (← s.operand geometry thread a)
        let bv ← bits width.bits (← s.operand geometry thread b)
        return next.writeIntegerResult signed dst (productBits part signed av bv)
  | .integerMad part signed width dst a b c =>
      if width=.w16 && profile.retainInteger16 s.pc then
        let av←s.integer16ArithmeticWord a (←s.operand geometry thread a) signed (profile.maskInteger16Input s.pc 0)
        let bv←s.integer16ArithmeticWord b (←s.operand geometry thread b) signed (profile.maskInteger16Input s.pc 1)
        let cv←match part with
          | .wide=>bits 32 (←s.operand geometry thread c)
          | _=>s.integer16ArithmeticWord c (←s.operand geometry thread c) signed (profile.maskInteger16Input s.pc 2)
        let value:=product16Retained part signed av bv+cv
        match part with
        | .wide=>return next.write dst (.bits 32 value)
        | _=>return next.writeInteger16 dst (profile.integer16Result s.pc signed value)
      else
        let av ← bits width.bits (← s.operand geometry thread a)
        let bv ← bits width.bits (← s.operand geometry thread b)
        let cv ← bits (productWidth part width.bits) (← s.operand geometry thread c)
        return next.writeIntegerResult signed dst (productBits part signed av bv + cv)
  | .realUnary op format mode dst source =>
      let value ← real format (← s.operand geometry thread source)
      return next.write dst (.real format (saturateReal mode (realUnary op value)))
  | .realBinary op format mode dst a b =>
      let av ← real format (← s.operand geometry thread a)
      let bv ← real format (← s.operand geometry thread b)
      return next.write dst (.real format (saturateReal mode (realBinary op av bv)))
  | .realFma format mode dst a b c =>
      let av ← real format (← s.operand geometry thread a)
      let bv ← real format (← s.operand geometry thread b)
      let cv ← real format (← s.operand geometry thread c)
      return next.write dst (.real format (saturateReal mode (realFma av bv cv)))
  | .compare comparison type dst complement a b combine =>
      let av ← s.operand geometry thread a
      let bv ← s.operand geometry thread b
      let cmp ← if integer16Type type && profile.retainInteger16 s.pc then do
          let physicalA←s.integer16ArithmeticWord a av (integer16Signed type) (profile.maskInteger16Input s.pc 0)
          let physicalB←s.integer16ArithmeticWord b bv (integer16Signed type) (profile.maskInteger16Input s.pc 1)
          pure (integerCompare comparison (integer16Signed type) physicalA physicalB)
        else match type with
        | .pred => throw .operandType
        | .raw width | .unsigned width =>
            pure (integerCompare comparison false (← bits width.bits av) (← bits width.bits bv))
        | .signed width =>
            pure (integerCompare comparison true (← bits width.bits av) (← bits width.bits bv))
        | .float format =>
            pure (realCompare comparison (← real format av) (← real format bv))
      let extra ← match combine with
        | none => pure true
        | some (_, p) => s.predicate p
      let (p, q) := combinePredicates (combine.map Prod.fst) cmp extra
      let state := next.write dst (.predicate p)
      return match complement with
        | none => state
        | some dst2 => state.write dst2 (.predicate q)
  | .select type dst a b predicate =>
      let av ← requireMoveType type (← s.operand geometry thread a)
      let bv ← requireMoveType type (← s.operand geometry thread b)
      let chooseA ← s.predicate predicate
      let value:=if chooseA then av else bv
      next.writeInputValue (if chooseA then a else b) type dst value (profile.retainInteger16 s.pc)
  | .predicateBinary op dst a b =>
      let av ← s.predicate a
      let bv ← s.predicate b
      return next.write dst (.predicate (predicateBinary op av bv))
  | .branch target => return { next with pc := target }
  | .exit =>
      return { next with
        status := .exited
        events := s.events ++ [
          { origin := .program ⟨geometry.threadId thread, s.instruction, 0, 0⟩
            kind := .threadExit }] }

noncomputable def stepScalar (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (oracle : Oracle) (instruction : ScalarInstruction) : MachineState :=
  match s.status with
  | .running =>
      let guard := match instruction.guard with
        | none => Except.ok true
        | some p => s.predicate p
      match guard with
      | .error reason => { s with status := .fault reason }
      | .ok false => s.advance
      | .ok true =>
          match s.evalScalar geometry thread profile oracle instruction.opcode with
          | .ok state => state
          | .error reason => { s with status := .fault reason }
  | _ => s

noncomputable def tickScalar (program : List ScalarInstruction)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) (s : MachineState) : MachineState :=
  match s.status with
  | .running =>
      match program[s.pc]? with
      | none => { s with status := .fault (.invalidPC s.pc) }
      | some instruction => s.stepScalar geometry thread profile oracle instruction
  | _ => s

noncomputable def runScalar (program : List ScalarInstruction)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) : Nat → MachineState
  | 0 => initial geometry thread
  | n+1 => tickScalar program geometry thread profile oracle
      (runScalar program geometry thread profile oracle n)

theorem tickScalar_exited (program : List ScalarInstruction)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) (s : MachineState)
    (h : s.status = .exited) :
    tickScalar program geometry thread profile oracle s = s := by
  simp [tickScalar, h]

theorem runScalar_after_exit (program : List ScalarInstruction)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) (n k : Nat)
    (h : (runScalar program geometry thread profile oracle n).status = .exited) :
    runScalar program geometry thread profile oracle (n+k) =
      runScalar program geometry thread profile oracle n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change tickScalar program geometry thread profile oracle
        (runScalar program geometry thread profile oracle (n+k)) =
        runScalar program geometry thread profile oracle n
      rw [ih]
      exact tickScalar_exited program geometry thread profile oracle _ h


theorem stepScalar_false_guard (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle)
    (predicate : PredicateOperand) (opcode : ScalarOpcode)
    (hrunning : s.status = .running) (hguard : s.predicate predicate = .ok false) :
    s.stepScalar geometry thread profile oracle ⟨some predicate, opcode⟩ = s.advance := by
  simp [stepScalar, hrunning, hguard]

theorem tickScalar_fault (program : List ScalarInstruction)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) (s : MachineState) (fault : MachineFault)
    (h : s.status = .fault fault) :
    tickScalar program geometry thread profile oracle s = s := by
  simp [tickScalar, h]

#print axioms stepScalar_false_guard

#print axioms runScalar_after_exit
end MachineState
end PTX.Model
