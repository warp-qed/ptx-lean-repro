import Common.Proof.Values.FiniteRules
namespace PTX.Model
set_option maxHeartbeats 500000

/-- Look up a component of one uniform finite list block. The result retains
the original event value; no ordering or scheduling meaning is assigned. -/
theorem flatMap_finRange_getElem?_of_uniform {α : Type} (n width : Nat)
    (f : Fin n → List α) (lengths : ∀ i,(f i).length=width)
    (i : Fin n) (offset : Nat) (within : offset<width) :
    ((List.finRange n).flatMap f)[width*i.val+offset]?=(f i)[offset]? := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add]
      exact List.getElem?_append_left (by rw [lengths 0];exact within)
    · have index : width*j.succ.val+offset=(f 0).length+(width*j.val+offset) := by
        rw [lengths 0]
        simp only [Fin.val_succ,Nat.mul_succ]
        omega
      rw [index,List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact ih (fun j=>f j.succ) (fun j=>lengths j.succ) j

#print axioms flatMap_finRange_getElem?_of_uniform
end PTX.Model
