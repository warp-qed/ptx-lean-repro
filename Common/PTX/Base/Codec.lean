import Common.PTX.Base.Value
import Common.PTX.Base.Packing

namespace PTX.Model

/-- Little-endian scalar bytes. Wider/vector instructions must split into the
scalar operations required by §8.2.4–8.2.5; this codec imposes no vector order. -/
def bitBytes (n : Nat) (value : BitVec (8*n)) : Fin n → BitVec 8 :=
  fun i => value.extractLsb' (8*i.val) 8

theorem bitBytes_injective (n : Nat) (x y : BitVec (8*n))
    (h : ∀ i, bitBytes n x i = bitBytes n y i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have hindex : i / 8 < n := by omega
  have hbit : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hsplit : 8 * (i / 8) + i % 8 = i := by omega
  have hb := congrArg (fun byte : BitVec 8 => byte.getLsbD (i % 8))
    (h ⟨i / 8, hindex⟩)
  simpa only [bitBytes, BitVec.getLsbD_extractLsb', hbit,
    decide_true, Bool.true_and, hsplit] using hb

def integerBytes (n : Nat) (value : BitVec (8*n)) : Fin n → SymbolicByte :=
  fun i => .bits (bitBytes n value i)

theorem integerBytes_injective (n : Nat) (x y : BitVec (8*n))
    (h : ∀ i, integerBytes n x i = integerBytes n y i) : x = y := by
  apply bitBytes_injective n x y
  intro i
  exact SymbolicByte.bits.inj (h i)

inductive IntegerWidth where
  | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq, Repr

def IntegerWidth.bits : IntegerWidth → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

def IntegerWidth.bytes (w : IntegerWidth) : Nat := w.bits / 8

theorem IntegerWidth.bits_eq (w : IntegerWidth) : w.bits = 8*w.bytes := by
  cases w <;> decide

inductive ScalarType where
  | pred
  | raw (width : IntegerWidth)
  | unsigned (width : IntegerWidth)
  | signed (width : IntegerWidth)
  | float (format : FloatFormat)
  deriving DecidableEq, Repr

def ScalarType.accepts (ty : ScalarType) (value : Scalar) : Prop :=
  match ty, value with
  | .pred, .predicate _ => True
  | .raw w, .bits n _ | .unsigned w, .bits n _ | .signed w, .bits n _ =>
      n = w.bits
  | .raw w, .real f _ => f.isHalf = true ∧ w = .w16
  | .raw w, .packedReal f lanes _ =>
      f.isHalf = true ∧ lanes * f.bytes = w.bytes
  | .float f, .real g _ => f = g
  | _, _ => False

instance (ty : ScalarType) (value : Scalar) : Decidable (ty.accepts value) := by
  cases ty <;> cases value <;> simp only [ScalarType.accepts] <;> infer_instance

/-- Matching-width words pass typed register/memory transfers as exact bits;
copying does not require a numeric interpretation. Typed Oracle answers keep
the separate `accepts` predicate. -/
def ScalarType.acceptsRegister (type : ScalarType) (value : Scalar) : Prop :=
  match type,value with
  | .float format,.bits width _ => width=8*format.bytes
  | .raw width,.real format _ => width.bytes=format.bytes
  | _,_ => type.accepts value

instance (type : ScalarType) (value : Scalar) : Decidable (type.acceptsRegister value) := by
  cases type <;> cases value <;> simp only [ScalarType.acceptsRegister] <;> infer_instance

/-- A raw memory word copies a same-width symbolic real without assigning
an IEEE bit pattern. Numeric Oracle reads retain the strict accepts predicate. -/
def ScalarType.acceptsMemoryRead (type : ScalarType) (value : Scalar) : Prop :=
  match type with
  | .raw _ => type.acceptsRegister value
  | _ => type.accepts value

instance (type : ScalarType) (value : Scalar) : Decidable (type.acceptsMemoryRead value) := by
  cases type <;> simp only [ScalarType.acceptsMemoryRead] <;> infer_instance

/-- Predicates have no direct scalar-memory encoding in PTX. -/
def ScalarType.memoryBytes : ScalarType → Option Nat
  | .pred => none
  | .raw w | .unsigned w | .signed w => some w.bytes
  | .float f => some f.bytes


structure EncodedScalar where
  size : Nat
  positive : 0 < size
  bytes : Fin size → SymbolicByte

def encodeInteger (width : IntegerWidth) (value : BitVec width.bits) : EncodedScalar :=
  { size := width.bytes
    positive := by cases width <;> decide
    bytes := integerBytes width.bytes (value.cast width.bits_eq) }

def encodeBitScalar (width : IntegerWidth) : Scalar → Option EncodedScalar
  | .bits n value =>
      if h : n = width.bits then some (encodeInteger width (value.cast h)) else none
  | _ => none

/-- Raw words retain equal-width symbolic reals and existing packed half
lanes, without IEEE conversion. Signed/unsigned encoders still accept only bits. -/
noncomputable def encodeRawScalar (width : IntegerWidth) : Scalar → Option EncodedScalar
  | .real format value =>
      if format.bytes = width.bytes then
        some ⟨format.bytes, format.bytes_positive, realBytes format value⟩
      else none
  | .packedReal format lanes values =>
      if h : 0 < lanes ∧ format.isHalf = true ∧ lanes * format.bytes = width.bytes then
        some ⟨lanes * format.bytes, Nat.mul_pos h.1 format.bytes_positive,
          packedRealBytes format lanes values⟩
      else none
  | value => encodeBitScalar width value

/-- Typed byte encoding used by oracle-driven loads and ordinary stores.
No arbitrary integer value is converted to a real or vice versa. -/
noncomputable def encodeMemoryValue (type : ScalarType) (value : Scalar) : Option EncodedScalar :=
  match type with
  | .pred => none
  | .raw w => encodeRawScalar w value
  | .unsigned w | .signed w => encodeBitScalar w value
  | .float f =>
      match value with
      | .real g x =>
          if g = f then some ⟨f.bytes, f.bytes_positive, realBytes f x⟩ else none
      | .bits width bits =>
          if sameWidth : width=8*f.bytes then
            some ⟨f.bytes,f.bytes_positive,integerBytes f.bytes (bits.cast sameWidth)⟩
          else none
      | _ => none

/- Observable equality of encoded scalar bytes determines the register value;
the signed/raw distinction belongs to the instruction, not to byte storage. -/
#print axioms bitBytes_injective
#print axioms integerBytes_injective
end PTX.Model
