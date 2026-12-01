import Common.PTX.WgmmaFragments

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

end PTX.Model
