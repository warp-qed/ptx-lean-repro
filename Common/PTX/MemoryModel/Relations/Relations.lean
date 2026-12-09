import Std

namespace PTX.Model
universe u
abbrev Rel (α : Type u) := α → α → Prop

namespace Rel
variable {α : Type u}
def union (r s : Rel α) : Rel α := fun x y => r x y ∨ s x y
def inter (r s : Rel α) : Rel α := fun x y => r x y ∧ s x y
def comp (r s : Rel α) : Rel α := fun x z => ∃ y, r x y ∧ s y z
def converse (r : Rel α) : Rel α := fun x y => r y x
def restrict (r : Rel α) (p : α → Prop) : Rel α :=
  fun x y => p x ∧ r x y ∧ p y
def optional (r : Rel α) : Rel α := fun x y => x = y ∨ r x y

/-- Nonempty finite paths; no fixed bound on path length. -/
inductive TC (r : Rel α) : Rel α where
  | edge {x y} : r x y → TC r x y
  | tail {x y z} : TC r x y → r y z → TC r x z

def Irreflexive (r : Rel α) : Prop := ∀ x, ¬ r x x
def Transitive (r : Rel α) : Prop := ∀ ⦃x y z⦄, r x y → r y z → r x z
def Acyclic (r : Rel α) : Prop := Irreflexive (TC r)
def Subset (r s : Rel α) : Prop := ∀ ⦃x y⦄, r x y → s x y

theorem tc_trans {r : Rel α} {x y z : α} (h : TC r x y)
    (k : TC r y z) : TC r x z := by
  induction k with
  | edge e => exact TC.tail h e
  | tail _ e ih => exact TC.tail (ih h) e

theorem tc_mono {r s : Rel α} (h : Subset r s) {x y : α}
    (p : TC r x y) : TC s x y := by
  induction p with
  | edge e => exact TC.edge (h e)
  | tail _ e ih => exact TC.tail ih (h e)

theorem tc_of_transitive {r : Rel α} (h : Transitive r) {x y : α}
    (p : TC r x y) : r x y := by
  induction p with
  | edge e => exact e
  | tail _ e ih => exact h ih e

theorem acyclic_irreflexive {r : Rel α} (h : Acyclic r) : Irreflexive r := by
  intro x hx
  exact h x (TC.edge hx)

theorem acyclic_asymmetric {r : Rel α} (h : Acyclic r) {x y : α}
    (hxy : r x y) : ¬ r y x := by
  intro hyx
  exact h x (TC.tail (TC.edge hxy) hyx)

end Rel
end PTX.Model
