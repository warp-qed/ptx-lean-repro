import Common.PTX.Base.Layouts.WgmmaFragments
import Common.PTX.Base.Layouts.WgmmaDescriptor
import Common.PTX.Syntax.Instruction

namespace PTX.Model

inductive WgmmaControlKind where
  | fence | commit | wait (pending : Nat)
  deriving DecidableEq, Repr

structure WgmmaControlRecord where
  pc : Nat
  kind : WgmmaControlKind
  deriving DecidableEq, Repr

/-- Warpgroup-relative logical thread. No particular kernel thread count or
block geometry is selected by this identity function. -/
def wgmmaThreadLane (thread : ThreadId) : Fin 128 :=
  ⟨32 * (thread.warp % 4) + thread.lane.val, by omega⟩

def sameWarpgroup (a b : ThreadId) : Prop :=
  a.cta = b.cta ∧ a.warp / 4 = b.warp / 4


/-- Register and shared forms are distinct ISA operand encodings. -/
inductive WgmmaAOperand where
  | registers (fragments : Fin 4 → Register)
  | shared (descriptor : Register) (transpose : Bool)

inductive WgmmaAStorage where
  | registers (fragments : Fin 4 → Register)
  | shared (descriptor : WgmmaDescriptor) (transpose : Bool)

def WgmmaAStorage.sameLayout (a b : WgmmaAStorage) : Prop :=
  match a, b with
  | .registers _, .registers _ => True
  | .shared da ta, .shared db tb => da = db ∧ ta = tb
  | _, _ => False

/-- f32 accumulator/result forms with f16 or bf16 multiplicands. N remains
the ISA parameter and is not selected by a kernel-specific common model. -/
structure WgmmaInstruction where
  n : WgmmaN
  format : FloatFormat
  destination : Fin n.accumulators → Register
  a : WgmmaAOperand
  b : Register
  transposeB : Bool
  scaleD : Operand
  negateA : Bool
  negateB : Bool

/-- Data read values and D results are recorded, not assumed to satisfy GEMM.
The value rule is guarded by actual synchronization in the global protocol. -/
structure WgmmaIssueRecord (n : WgmmaN) where
  pc : Nat
  format : FloatFormat
  destination : Fin n.accumulators → Register
  aStorage : WgmmaAStorage
  bDescriptor : WgmmaDescriptor
  transposeB : Bool
  accumulate : Bool
  negateA : Bool
  negateB : Bool
  a : Fin 8 → ℝ
  b : Fin (n.val + 1) → ℝ
  accumulator : Fin n.accumulators → ℝ
  result : Fin n.accumulators → ℝ


theorem warpgroup_lane_identifies_thread (a b : ThreadId)
    (hgroup : sameWarpgroup a b) (hlane : wgmmaThreadLane a = wgmmaThreadLane b) :
    a = b := by
  rcases a with ⟨ca, wa, la⟩
  rcases b with ⟨cb, wb, lb⟩
  obtain ⟨hc, hw⟩ := hgroup
  have hv := congrArg Fin.val hlane
  change 32 * (wa % 4) + la.val = 32 * (wb % 4) + lb.val at hv
  have hwarp : wa = wb := by
    have ha := la.isLt
    have hb := lb.isLt
    change wa / 4 = wb / 4 at hw
    omega
  have hlanes : la = lb := Fin.ext (by have ha := la.isLt; have hb := lb.isLt; omega)
  cases hc
  cases hwarp
  cases hlanes
  rfl

end PTX.Model
