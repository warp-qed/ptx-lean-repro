import Common.PTX.Base.Packing

namespace PTX.Model

inductive ShuffleMode where
  | up | down | butterfly | index
  deriving DecidableEq, Repr

structure ShuffleControl where
  offset : BitVec 32
  clamp : BitVec 32
  members : BitVec 32

/-- PTX 9.4 §9.7.10.6 pseudocode, including the documented up-mode
comparison against maxLane. Source indices use signed arithmetic before the
range check; subtracting below lane zero must not wrap to lane 31. -/
def shufflePartner (mode : ShuffleMode) (lane : Fin 32)
    (control : ShuffleControl) : Fin 32 × Bool :=
  let laneBits := BitVec.ofNat 5 lane.val
  let offset := control.offset.extractLsb' 0 5
  let clamp := control.clamp.extractLsb' 0 5
  let segment := control.clamp.extractLsb' 8 5
  let minLane := laneBits &&& segment
  let maxLane := minLane ||| (clamp &&& ~~~segment)
  let candidate : Int := match mode with
    | .up => (lane.val : Int) - offset.toNat
    | .down => (lane.val : Int) + offset.toNat
    | .butterfly => (laneBits ^^^ offset).toNat
    | .index => (minLane ||| (offset &&& ~~~segment)).toNat
  let bounded : Bool := match mode with
    | .up => decide ((maxLane.toNat : Int) ≤ candidate)
    | _ => decide (candidate ≤ (maxLane.toNat : Int))
  if h : 0 ≤ candidate ∧ candidate < 32 ∧ bounded = true then
    (⟨candidate.toNat, by omega⟩, true)
  else (lane, false)

def shuffleWord : Scalar → Prop
  | .bits width _ => width = 32
  | .real format _ => format = .f32 ∨ format = .tf32
  | .packedReal format lanes _ => format.isHalf = true ∧ lanes * format.bytes = 4
  | _ => False

instance (value : Scalar) : Decidable (shuffleWord value) := by
  cases value <;> simp only [shuffleWord] <;> infer_instance

structure ShuffleRecord where
  mode : ShuffleMode
  control : ShuffleControl
  input : Scalar
  output : Scalar

def ShuffleControl.includes (c : ShuffleControl) (lane : Fin 32) : Prop :=
  c.members.getLsbD lane.val = true

/-- Boundary and segmented-lane arithmetic checks use kernel reduction,
not native evaluation or an external bitvector solver. -/
theorem shuffle_up_underflow :
    shufflePartner .up ⟨0, by decide⟩ ⟨1, 0, 0xffffffff⟩ =
      (⟨0, by decide⟩, false) := by decide

theorem shuffle_down_overflow :
    shufflePartner .down ⟨31, by decide⟩ ⟨1, 31, 0xffffffff⟩ =
      (⟨31, by decide⟩, false) := by decide

theorem shuffle_index_broadcast_zero :
    ∀ lane : Fin 32,
      shufflePartner .index lane ⟨0, 31, 0xffffffff⟩ =
        (⟨0, by decide⟩, true) := by decide

end PTX.Model
