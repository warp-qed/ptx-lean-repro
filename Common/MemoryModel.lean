import Common.Types

namespace PTX

/-- An input read can see initialization or an in-execution write at its address.
This intentionally admits future writes: a conservative fragment, not full PTX. -/
def ReadSource (initial : Mem) (writes : List Event) (a : Nat) (v : Word) : Prop :=
  v = initial a ∨ Event.write a v ∈ writes

/-- A synchronized final observer sees a unique value written to an address.
If there is no write, the observer preserves initialization. Conflicting writes
are deliberately unconstrained here; kernel proofs must establish uniqueness. -/
def ObserverOK (initial observed : Mem) (writes : List Event) : Prop :=
  (∀ a v, Event.write a v ∈ writes →
    (∀ w, Event.write a w ∈ writes → w = v) → observed a = v) ∧
  (∀ a, (∀ v, Event.write a v ∉ writes) → observed a = initial a)

end PTX
