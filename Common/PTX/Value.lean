import Mathlib.Basic.Real.Basic
import Common.PTX.Address

namespace PTX.Model

/-- Formats carried by the paper's real-number abstraction. The format tag is
preserved even though arithmetic uses exact reals rather than IEEE rounding. -/
inductive FloatFormat where
  | f16 | bf16 | f32 | f64 | tf32
  deriving DecidableEq, Repr

def FloatFormat.bytes : FloatFormat → Nat
  | .f16 | .bf16 => 2
  | .f32 | .tf32 => 4
  | .f64 => 8

theorem FloatFormat.bytes_positive (f : FloatFormat) : 0 < f.bytes := by
  cases f <;> decide

/-- One physical byte may carry a symbolic fragment of a real, as in the paper.
The index and format prevent partial/mismatched fragments being decoded as an
unrelated real. Integer bytes remain actual eight-bit bitvectors. -/
inductive SymbolicByte where
  | bits (value : BitVec 8)
  | realFragment (format : FloatFormat) (value : ℝ) (index : Fin format.bytes)

abbrev InitialMemory := PhysicalByte → SymbolicByte

def realBytes (format : FloatFormat) (value : ℝ) :
    Fin format.bytes → SymbolicByte :=
  fun index => .realFragment format value index

def RepresentsReal (format : FloatFormat)
    (payload : Fin format.bytes → SymbolicByte) (value : ℝ) : Prop :=
  ∀ i, payload i = .realFragment format value i

theorem realBytes_represents (format : FloatFormat) (value : ℝ) :
    RepresentsReal format (realBytes format value) value := by
  intro i
  rfl

theorem represented_real_unique (format : FloatFormat)
    (payload : Fin format.bytes → SymbolicByte) (x y : ℝ)
    (hx : RepresentsReal format payload x) (hy : RepresentsReal format payload y) :
    x = y := by
  let i : Fin format.bytes := ⟨0, format.bytes_positive⟩
  have h := (hx i).symm.trans (hy i)
  cases h
  rfl

/-- Scalar registers retain their width/format; no universal u32 register file. -/
inductive Scalar where
  | predicate (value : Bool)
  | bits (width : Nat) (value : BitVec width)
  | real (format : FloatFormat) (value : ℝ)

/-- External answers include byte payloads for memory-to-memory transfers.
Transporting symbolic real fragments is not a float-to-integer bitcast. The
ordinary register file still contains typed Scalar values. -/
inductive OracleValue where
  | scalar (value : Scalar)
  | bytes (size : Nat) (payload : Fin size → SymbolicByte)

/-- Exact real arithmetic is the paper's stated floating-point semantics.
These definitions are not IEEE implementations and make no numerical claim. -/
def realFma (a b c : ℝ) : ℝ := a * b + c

#print axioms represented_real_unique
end PTX.Model
