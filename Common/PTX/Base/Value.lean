import Mathlib.Basic.Real.Basic
import Common.PTX.Base.Address
import Common.PTX.Base.Finite
import Common.PTX.Base.Layouts.TensorMap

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
  | tensorMapFragment (map : TensorMap2D) (index : Fin 128)

abbrev InitialMemory := PhysicalByte → SymbolicByte

/-- Canonical floating zero uses zero bytes, so memory zero-fill and a
subsequent typed floating load are compatible. Other reals remain symbolic;
this does not provide arbitrary IEEE bit reinterpretation. -/
noncomputable def realBytes (format : FloatFormat) (value : ℝ) :
    Fin format.bytes → SymbolicByte := by
  classical
  exact fun index => if value = 0 then .bits 0 else .realFragment format value index

def RepresentsReal (format : FloatFormat)
    (payload : Fin format.bytes → SymbolicByte) (value : ℝ) : Prop :=
  ∀ i, payload i = realBytes format value i

theorem realBytes_zero (format : FloatFormat) (i : Fin format.bytes) :
    realBytes format 0 i = .bits 0 := by
  simp [realBytes]

theorem realBytes_represents (format : FloatFormat) (value : ℝ) :
    RepresentsReal format (realBytes format value) value := by
  intro i
  rfl

theorem represented_real_unique (format : FloatFormat)
    (payload : Fin format.bytes → SymbolicByte) (x y : ℝ)
    (hx : RepresentsReal format payload x) (hy : RepresentsReal format payload y) :
    x = y := by
  classical
  let i : Fin format.bytes := ⟨0, format.bytes_positive⟩
  have h := (hx i).symm.trans (hy i)
  by_cases hx0 : x = 0
  · by_cases hy0 : y = 0
    · exact hx0.trans hy0.symm
    · simp [realBytes, hx0, hy0] at h
  · by_cases hy0 : y = 0
    · simp [realBytes, hx0, hy0] at h
    · have equal : SymbolicByte.realFragment format x i =
          SymbolicByte.realFragment format y i := by
        simpa [realBytes, hx0, hy0] using h
      cases equal
      rfl

theorem zero_fill_represents_real_zero (format : FloatFormat) :
    RepresentsReal format (fun _ => .bits 0) 0 := by
  intro i
  exact (realBytes_zero format i).symm

/-- Scalar registers retain their width/format; no universal u32 register file. -/
inductive Scalar where
  | predicate (value : Bool)
  | bits (width : Nat) (value : BitVec width)
  | real (format : FloatFormat) (value : ℝ)
  | packedReal (format : FloatFormat) (lanes : Nat) (values : Fin lanes → ℝ)

/-- External answers include byte payloads for memory-to-memory transfers.
Transporting symbolic real fragments is not a float-to-integer bitcast. The
ordinary register file still contains typed Scalar values. -/
inductive OracleValue where
  | scalar (value : Scalar)
  | tensorMap2D (map : TensorMap2D)
  | bytes (size : Nat) (payload : Fin size → SymbolicByte)
  | permutation (size : Nat) (order : EventOrder size)

/-- Exact real arithmetic is the paper's stated floating-point semantics.
These definitions are not IEEE implementations and make no numerical claim. -/
def realFma (a b c : ℝ) : ℝ := a * b + c

#print axioms represented_real_unique
end PTX.Model
