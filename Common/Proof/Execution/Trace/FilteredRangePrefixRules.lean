import Common.PTX.Execution.Execution

namespace PTX.Model

/-- A finite dynamic-history count is unchanged by an enumerated suffix
whose entries cannot satisfy the predicate. -/
theorem filter_range_eq_prefix (predicate : Nat → Bool) (short long : Nat)
    (bound : short≤long) (absent : ∀ index,short ≤ index → predicate index=false) :
    (List.range long).filter predicate=(List.range short).filter predicate := by
  induction long with
  | zero=>
    have same : short=0:=by omega
    subst short
    rfl
  | succ long ih=>
    by_cases inside : short≤long
    · rw [List.range_succ,List.filter_append,ih inside]
      simp [absent long inside]
    · have same : short=long+1:=by omega
      subst short
      rfl

#print axioms filter_range_eq_prefix
end PTX.Model
