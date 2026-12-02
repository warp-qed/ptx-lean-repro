import Common.PTX.Instruction
import Common.PTX.Event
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

def write (s : MachineState) (dst : Register) (value : Scalar) : MachineState :=
  { s with registers := put s.registers dst (some value) }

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

def real (format : FloatFormat) : Scalar → Except MachineFault ℝ
  | .real f value => if f = format then .ok value else .error .operandType
  | .bits width value =>
      if width = 8 * format.bytes ∧ value = 0 then .ok 0 else .error .operandType
  | _ => .error .operandType

def requireType (type : ScalarType) (value : Scalar) : Except MachineFault Scalar :=
  if type.accepts value then .ok value else .error .operandType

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
      let value ← requireType type value
      return state.advance.write dst value
  | .integerConvert conversion dst source =>
      let (value,state) ← s.readMoveOperand geometry thread oracle source
      let bitsValue ← bits conversion.sourceWidth.bits value
      return state.advance.write dst (.bits conversion.destinationWidth.bits
        (conversion.apply bitsValue))
  | .integerBinary op signed width dst a b =>
      let av ← bits width.bits (← s.operand geometry thread a)
      let bv ← bits width.bits (← s.operand geometry thread b)
      let (value, state) ← next.chooseInteger oracle (integerBinary profile op signed av bv)
      return state.write dst (.bits width.bits value)
  | .integerUnary op width dst source =>
      let value ← bits width.bits (← s.operand geometry thread source)
      return next.write dst (.bits width.bits (integerUnary op value))
  | .shift left signed width dst a count =>
      let av ← bits width.bits (← s.operand geometry thread a)
      let cv ← bits 32 (← s.operand geometry thread count)
      return next.write dst (.bits width.bits (integerShift left signed av cv))
  | .product part signed width dst a b =>
      let av ← bits width.bits (← s.operand geometry thread a)
      let bv ← bits width.bits (← s.operand geometry thread b)
      return next.write dst (.bits (productWidth part width.bits)
        (productBits part signed av bv))
  | .integerMad part signed width dst a b c =>
      let av ← bits width.bits (← s.operand geometry thread a)
      let bv ← bits width.bits (← s.operand geometry thread b)
      let cv ← bits (productWidth part width.bits) (← s.operand geometry thread c)
      return next.write dst (.bits (productWidth part width.bits)
        (productBits part signed av bv + cv))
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
      let cmp ← match type with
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
      let av ← requireType type (← s.operand geometry thread a)
      let bv ← requireType type (← s.operand geometry thread b)
      let chooseA ← s.predicate predicate
      return next.write dst (if chooseA then av else bv)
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
