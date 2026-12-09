import Std

namespace PTX.Model

/-- Finite typed traversal, in increasing index order. This is used for
register operands/oracle results, not to impose a memory-event order. -/
def traverseFin {α ε : Type} : (n : Nat) → (Fin n → Except ε α) → Except ε (Fin n → α)
  | 0, _ => .ok (fun i => Fin.elim0 i)
  | n+1, action => do
      let head ← action ⟨0, by omega⟩
      let tail ← traverseFin n (fun i => action i.succ)
      return Fin.cases head tail

/-- A finite permutation encodes unspecified component order, not memory
semantics. Injective ranks in Fin n give a strict total order of n components. -/
structure EventOrder (size : Nat) where
  rank : Fin size → Fin size
  injective : ∀ x y, rank x = rank y → x = y

def EventOrder.identity (size : Nat) : EventOrder size :=
  ⟨id, fun _ _ h => h⟩

theorem EventOrder.compare {size : Nat} (order : EventOrder size)
    (x y : Fin size) (hne : x ≠ y) :
    (order.rank x).val < (order.rank y).val ∨ (order.rank y).val < (order.rank x).val := by
  have hd : (order.rank x).val ≠ (order.rank y).val := by
    intro h
    exact hne (order.injective x y (Fin.ext h))
  omega

end PTX.Model
