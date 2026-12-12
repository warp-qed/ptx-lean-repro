import Common.PTX.Base.Codec

namespace PTX.Model

inductive SignedDivisionRounding where
  | towardZero | towardNegativeInfinity
  deriving DecidableEq, Repr

/-- Static machine/compiler choices for a16bit instruction. Promoted
arithmetic may mask EACH16bit data operand independently and independently
canonicalize its16bit result. Fields never depend on values,thread or dynamic
iteration. Ordinary mov/selp copies follow the promoted/narrow path;typed
loads and explicit cvt keep their own canonical input boundaries. -/
structure Integer16Execution where
  promoted : Bool
  canonicalArithmeticInput0 : Bool := false
  canonicalArithmeticInput1 : Bool := false
  canonicalArithmeticInput2 : Bool := false
  canonicalArithmeticResult : Bool := false
  /-- Conservative choice for the promoted datapath: retain the nominal
  shift-count clamp, or perform a full32-bit shift. Fixed per static PC. -/
  physicalShiftCount : Bool := false
  deriving DecidableEq,Repr

namespace Integer16Execution
/-- Native16bit arithmetic and canonical transfers. -/
def narrow : Integer16Execution := ⟨false,true,true,true,true,false⟩
/-- Promoted arithmetic with all existing physical precision retained. -/
def retain32 : Integer16Execution := ⟨true,false,false,false,false,false⟩
/-- Compiler masks at arithmetic inputs,then retains the promoted result. -/
def canonicalInputs32 : Integer16Execution := ⟨true,true,true,true,false,false⟩
/-- Compiler retains input precision,then canonicalizes the16bit result. -/
def canonicalResult32 : Integer16Execution := ⟨true,false,false,false,true,false⟩
/-- Full32-bit promoted arithmetic,including the shift's32-bit clamp.
This is an additional conservative execution choice,not a hardware claim. -/
def physical32 : Integer16Execution := ⟨true,false,false,false,false,true⟩
end Integer16Execution

/-- Machine-specific choices are fixed for a launch,not selected per dynamic step.
Signed remainder rounding follows PTX9.4 §9.7.1.10. -/
structure MachineProfile where
  signedDivisionRounding : SignedDivisionRounding
  integer16Execution : Nat → Integer16Execution := fun _=>.narrow

def MachineProfile.retainInteger16 (profile : MachineProfile) (pc : Nat) : Bool :=
  (profile.integer16Execution pc).promoted

def MachineProfile.maskInteger16Input (profile : MachineProfile) (pc : Nat)
    (operand : Fin 3) : Bool :=
  match operand.val with
  | 0 => (profile.integer16Execution pc).canonicalArithmeticInput0
  | 1 => (profile.integer16Execution pc).canonicalArithmeticInput1
  | _ => (profile.integer16Execution pc).canonicalArithmeticInput2

/-- Only a declared16bit arithmetic RESULT is canonicalized. Wide products
still have declared32bit results;predicates and u32 shift counts are separate. -/
def MachineProfile.integer16Result (profile : MachineProfile) (pc : Nat)
    (signed : Bool) (word : BitVec 32) : BitVec 32 :=
  if (profile.integer16Execution pc).canonicalArithmeticResult then
    if signed then (word.setWidth 16).signExtend 32 else (word.setWidth 16).setWidth 32
  else word

inductive IntegerBinary where
  | add | sub | mulLow | bitAnd | bitOr | bitXor | min | max | div | rem
  deriving DecidableEq, Repr

/-- Unspecified integer results are consumed from the execution oracle.
In particular div/rem by zero do not inherit Lean's fixed zero convention. -/
inductive IntegerOutcome (width : Nat) where
  | value (result : BitVec width)
  | unspecified
  deriving DecidableEq, Repr

def IntegerOutcome.Allows {width : Nat} (outcome : IntegerOutcome width)
    (result : BitVec width) : Prop :=
  match outcome with
  | .value expected => result = expected
  | .unspecified => True

def signedQuotient (profile : MachineProfile) {width : Nat}
    (a b : BitVec width) : BitVec width :=
  match profile.signedDivisionRounding with
  | .towardZero => a.sdiv b
  | .towardNegativeInfinity => BitVec.ofInt width (a.toInt.fdiv b.toInt)

def signedRemainder (profile : MachineProfile) {width : Nat}
    (a b : BitVec width) : BitVec width :=
  match profile.signedDivisionRounding with
  | .towardZero => a.srem b
  | .towardNegativeInfinity => BitVec.ofInt width (a.toInt.fmod b.toInt)

/-- Arithmetic on width-preserving integer bit patterns. Opcode-specific legal
type/qualifier combinations are validated by the instruction layer. -/
def integerBinary (profile : MachineProfile) (op : IntegerBinary)
    (signed : Bool) {width : Nat} (a b : BitVec width) : IntegerOutcome width :=
  match op with
  | .add => .value (a + b)
  | .sub => .value (a - b)
  | .mulLow => .value (a * b)
  | .bitAnd => .value (a &&& b)
  | .bitOr => .value (a ||| b)
  | .bitXor => .value (a ^^^ b)
  | .min => .value (if signed then
      (if a.toInt ≤ b.toInt then a else b)
    else (if a.toNat ≤ b.toNat then a else b))
  | .max => .value (if signed then
      (if a.toInt ≤ b.toInt then b else a)
    else (if a.toNat ≤ b.toNat then b else a))
  | .div =>
      if b = 0 then .unspecified
      else .value (if signed then signedQuotient profile a b else a.udiv b)
  | .rem =>
      if b = 0 then .unspecified
      else .value (if signed then signedRemainder profile a b else a.umod b)

inductive IntegerUnary where
  | neg | abs | bitNot
  deriving DecidableEq, Repr

def integerUnary (op : IntegerUnary) {width : Nat} (a : BitVec width) : BitVec width :=
  match op with
  | .neg => -a
  | .abs => a.abs
  | .bitNot => ~~~a

/-- §9.7.9.8–9.7.9.9: the shift count is u32 and clamps at the width. -/
def integerShift (left signed : Bool) {width : Nat}
    (a : BitVec width) (count : BitVec 32) : BitVec width :=
  let amount := min count.toNat width
  if left then a <<< amount
  else if signed then a.sshiftRight amount
  else a >>> amount

def integerWideProduct (signed : Bool) {width : Nat}
    (a b : BitVec width) : BitVec (2*width) :=
  if signed then BitVec.ofInt (2*width) (a.toInt * b.toInt)
  else BitVec.ofNat (2*width) (a.toNat * b.toNat)

def integerHighProduct (signed : Bool) {width : Nat}
    (a b : BitVec width) : BitVec width :=
  (integerWideProduct signed a b).extractLsb' width width

inductive IntegerComparison where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def integerCompare (op : IntegerComparison) (signed : Bool) {width : Nat}
    (a b : BitVec width) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => if signed then a.slt b else a.ult b
  | .le => if signed then a.sle b else a.ule b
  | .gt => if signed then b.slt a else b.ult a
  | .ge => if signed then b.sle a else b.ule a

inductive RealBinary where
  | add | sub | mul | div | min | max
  deriving DecidableEq, Repr

/-- Exact-real abstraction stated in §3.2. No IEEE error/rounding theorem is
asserted by these operations. Qualifier handling belongs to the decoder. -/
noncomputable def realBinary (op : RealBinary) (a b : ℝ) : ℝ :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b
  | .min => min a b
  | .max => max a b


inductive PredicateBinary where
  | and | or | xor
  deriving DecidableEq, Repr

def predicateBinary (op : PredicateBinary) (a b : Bool) : Bool :=
  match op with
  | .and => a && b
  | .or => a || b
  | .xor => xor a b

/-- setp's optional second destination complements the comparison before
combining with c; it is not generally the complement of the final first result. -/
def combinePredicates (operation : Option PredicateBinary)
    (comparison extra : Bool) : Bool × Bool :=
  match operation with
  | none => (comparison, !comparison)
  | some op => (predicateBinary op comparison extra,
      predicateBinary op (!comparison) extra)

noncomputable def realCompare (op : IntegerComparison) (a b : ℝ) : Bool := by
  classical
  exact match op with
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (b < a)
  | .ge => decide (b ≤ a)

theorem div_zero_allows_every_word (profile : MachineProfile) (signed : Bool)
    {width : Nat} (a result : BitVec width) :
    (integerBinary profile .div signed a 0).Allows result := by
  simp [integerBinary, IntegerOutcome.Allows]

theorem rem_zero_allows_every_word (profile : MachineProfile) (signed : Bool)
    {width : Nat} (a result : BitVec width) :
    (integerBinary profile .rem signed a 0).Allows result := by
  simp [integerBinary, IntegerOutcome.Allows]

#print axioms div_zero_allows_every_word
#print axioms rem_zero_allows_every_word
end PTX.Model
