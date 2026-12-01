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

end PTX.Model
