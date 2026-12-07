import Common.PTX.Codec

namespace PTX.Model

inductive SignedDivisionRounding where
  | towardZero | towardNegativeInfinity
  deriving DecidableEq, Repr

/-- A fixed compilation/execution profile states whether a16bit instruction
retains physical32bit precision or establishes a logical16bit boundary.
The policy is indexed by static PC, never by Oracle answers or loop iteration. -/
inductive Integer16Execution where
  | narrow | retain32
  deriving DecidableEq, Repr

/-- Machine-specific choices are fixed for a launch, not selected per dynamic step.
Signed remainder rounding follows PTX9.4 §9.7.1.10. -/
structure MachineProfile where
  signedDivisionRounding : SignedDivisionRounding
  integer16Execution : Nat → Integer16Execution := fun _=>.narrow

def MachineProfile.retainInteger16 (profile : MachineProfile) (pc : Nat) : Bool :=
  profile.integer16Execution pc == .retain32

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
