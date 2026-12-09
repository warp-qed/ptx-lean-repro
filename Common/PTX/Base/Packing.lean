import Common.PTX.Base.Value

namespace PTX.Model

def FloatFormat.isHalf (format : FloatFormat) : Bool :=
  format == .f16 || format == .bf16

/-- Register packing preserves exact real lanes; it does not expose IEEE bits.
Byte order is lane-major, with each lane occupying its format's byte width. -/
noncomputable def packedRealBytes (format : FloatFormat) (lanes : Nat)
    (values : Fin lanes → ℝ) : Fin (lanes * format.bytes) → SymbolicByte :=
  fun index =>
    realBytes format
      (values ⟨index.val / format.bytes, by
        exact (Nat.div_lt_iff_lt_mul format.bytes_positive).mpr index.isLt⟩)
      ⟨index.val % format.bytes, Nat.mod_lt _ format.bytes_positive⟩

/-- A typed view used by half/bfloat tensor operands. The all-zero integer word
also represents packed real zeros. Arbitrary integer bits are not decoded as
IEEE floats: that reinterpretation remains outside the paper's abstraction. -/
def packedHalfView (format : FloatFormat) (lanes : Nat) :
    Scalar → Option (Fin lanes → ℝ)
  | .packedReal actual n values =>
      if format.isHalf then
        if actual = format then
          if hlanes : n = lanes then some (fun i => values (i.cast hlanes.symm))
          else none
        else none
      else none
  | .bits width bits =>
      if format.isHalf && width == 8 * (lanes * format.bytes) && bits == 0 then
        some (fun _ => 0)
      else none
  | .real actual value =>
      if format.isHalf && actual == format && lanes == 1 then some (fun _ => value)
      else none
  | _ => none

theorem packedRealBytes_zero (format : FloatFormat) (lanes : Nat)
    (i : Fin (lanes * format.bytes)) :
    packedRealBytes format lanes (fun _ => 0) i = .bits 0 := by
  simp [packedRealBytes, realBytes_zero]

def packedByteIndex (format : FloatFormat) (lanes : Nat)
    (lane : Fin lanes) (byte : Fin format.bytes) : Fin (lanes * format.bytes) :=
  ⟨lane.val * format.bytes + byte.val, by
    calc
      _ < lane.val * format.bytes + format.bytes :=
        Nat.add_lt_add_left byte.isLt _
      _ = (lane.val + 1) * format.bytes := by rw [Nat.add_mul]; simp
      _ ≤ lanes * format.bytes := Nat.mul_le_mul_right _ lane.isLt⟩

theorem packedRealBytes_component (format : FloatFormat) (lanes : Nat)
    (values : Fin lanes → ℝ) (lane : Fin lanes) (byte : Fin format.bytes) :
    packedRealBytes format lanes values (packedByteIndex format lanes lane byte) =
      realBytes format (values lane) byte := by
  have hdiv : (packedByteIndex format lanes lane byte).val / format.bytes = lane.val := by
    change (lane.val * format.bytes + byte.val) / format.bytes = lane.val
    rw [Nat.mul_comm lane.val format.bytes, Nat.mul_add_div format.bytes_positive]
    simp [Nat.div_eq_of_lt byte.isLt]
  have hmod : (packedByteIndex format lanes lane byte).val % format.bytes = byte.val := by
    exact Nat.mul_add_mod_of_lt byte.isLt
  simp only [packedRealBytes]
  congr 2
  · exact Fin.ext hdiv

theorem packedRealBytes_injective (format : FloatFormat) (lanes : Nat)
    (left right : Fin lanes → ℝ)
    (h : ∀ i, packedRealBytes format lanes left i = packedRealBytes format lanes right i) :
    left = right := by
  funext lane
  apply represented_real_unique format (realBytes format (left lane))
    (left lane) (right lane) (realBytes_represents format (left lane))
  intro byte
  have equal := h (packedByteIndex format lanes lane byte)
  rw [packedRealBytes_component, packedRealBytes_component] at equal
  exact equal

end PTX.Model
