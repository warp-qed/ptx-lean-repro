import Common.PTX.Base.Layouts.Swizzle

namespace PTX.Model

/-- Byte-sized CUDA tiled tensor types. Sub-byte padding/interleaving and
OOB-NaN require additional representations; this module does not coerce them
to an ordinary byte-sized element. Copying preserves symbolic data bytes. -/
inductive TensorElementType where
  | u8 | u16 | u32 | s32 | u64 | s64
  | f16 | bf16 | f32 | f64 | tf32 | f32ftz | tf32ftz
  deriving DecidableEq, Repr

def TensorElementType.bytes : TensorElementType → Nat
  | .u8 => 1
  | .u16 | .f16 | .bf16 => 2
  | .u32 | .s32 | .f32 | .tf32 | .f32ftz | .tf32ftz => 4
  | .u64 | .s64 | .f64 => 8

def TensorElementType.transportSupported : TensorElementType → Bool
  | .tf32 | .f32ftz | .tf32ftz => false
  | _ => true

theorem TensorElementType.bytes_positive (element : TensorElementType) :
    0 < element.bytes := by cases element <;> decide

/-- Semantic properties of a CUDA-encoded 2D .tile tensor map.
This is an opaque-object abstraction, not an undocumented binary encoder.
The bridge to physical CUDA API bytes remains an external correspondence
obligation. The separate replacement evaluator updates the represented
global-address field; interleave and other ranks require additional forms. -/
structure TensorMap2D where
  element : TensorElementType
  base : BitVec 64
  width : Nat
  height : Nat
  pitch : Nat
  boxWidth : Nat
  boxHeight : Nat
  stepY : Nat
  swizzle : Swizzle16Mode
  deriving DecidableEq, Repr

def tensorSwizzleWidth : Swizzle16Mode → Nat
  | .none => 0 | .b32 => 32 | .b64 => 64 | .b128 => 128

/-- Host encoder conditions for noninterleaved 2D .tile with zero OOB fill.
The dimension-0 element stride is one (the host API ignores its array entry).
Further PTX operand alignment checks are performed by the instruction backend. -/
def TensorMap2D.valid (map : TensorMap2D) : Prop :=
  map.base.toNat % 16 = 0 ∧
  0 < map.width ∧ map.width ≤ 2^32 ∧
  0 < map.height ∧ map.height ≤ 2^32 ∧
  map.width * map.element.bytes ≤ map.pitch ∧
  map.pitch % 16 = 0 ∧ map.pitch < 2^40 ∧
  0 < map.boxWidth ∧ map.boxWidth ≤ 256 ∧
  0 < map.boxHeight ∧ map.boxHeight ≤ 256 ∧
  (map.boxWidth * map.element.bytes) % 16 = 0 ∧
  0 < map.stepY ∧ map.stepY ≤ 8 ∧
  (map.swizzle = .none ∨
    map.boxWidth * map.element.bytes ≤ tensorSwizzleWidth map.swizzle)

instance tensorMap2DValidDecidable (map : TensorMap2D) : Decidable map.valid := by
  unfold TensorMap2D.valid
  infer_instance

def TensorMap2D.rows (map : TensorMap2D) : Nat :=
  (map.boxHeight + map.stepY - 1) / map.stepY

def TensorMap2D.elements (map : TensorMap2D) : Nat := map.boxWidth * map.rows

def TensorMap2D.transferBytes (map : TensorMap2D) : Nat :=
  map.elements * map.element.bytes

/-- Signed s32 coordinates must remain signed until bounds testing. An OOB
element has no global source read and is zero-filled by the incoming copy. -/
def TensorMap2D.sourceByte (map : TensorMap2D) (x y : Int)
    (column row : Nat) : Option Nat :=
  let gx := x + column
  let gy := y + row * map.stepY
  if 0 ≤ gx ∧ gx < (map.width : Int) ∧ 0 ≤ gy ∧ gy < (map.height : Int) then
    some (map.base.toNat + gx.toNat * map.element.bytes + gy.toNat * map.pitch)
  else none

/-- Actual shared byte address, before overflow validation. Applying the
permutation to the absolute address retains the documented row offset when
the buffer is 128B aligned but not aligned to a complete swizzle period.
This is TMA's byte permutation, not a raw WGMMA descriptor decoder. -/
def TensorMap2D.sharedByte (map : TensorMap2D) (base : BitVec 64)
    (element : Nat) : BitVec 64 :=
  swizzle16 map.swizzle (base + BitVec.ofNat 64 (element * map.element.bytes))

theorem tensor_map_negative_column_zero_fills (map : TensorMap2D) (x y : Int)
    (column row : Nat) (h : x + (column : Int) < 0) :
    map.sourceByte x y column row = none := by
  simp [TensorMap2D.sourceByte, show ¬0 ≤ x + (column : Int) by omega]

theorem tensor_map_stride_two_ceil (map : TensorMap2D) (hbox : map.boxHeight = 5)
    (hstep : map.stepY = 2) : map.rows = 3 := by
  simp [TensorMap2D.rows, hbox, hstep]

end PTX.Model
