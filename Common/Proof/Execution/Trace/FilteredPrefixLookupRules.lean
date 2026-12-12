import Common.Proof.Values.FiniteRules

namespace PTX.Model
universe u v

/-- Appending events erased by a projection preserves every projected
lookup, including IDs outside the prefix. No graph order is inferred. -/
theorem projected_lookup_append_of_tail_none {α : Type u} {β : Type v}
    (prefixEvents tailEvents : List α) (project : α → Option β)
    (invisible : ∀ event∈tailEvents,project event=none) (id : Nat) :
    ((prefixEvents++tailEvents)[id]?).bind project=(prefixEvents[id]?).bind project := by
  by_cases inside : id<prefixEvents.length
  · rw [List.getElem?_append_left inside]
  · have headNone : prefixEvents[id]?=none:=by
      cases found : prefixEvents[id]? with
      | none=>rfl
      | some event=>
        have bound:=(List.getElem?_eq_some_iff.mp found).1
        omega
    rw [List.getElem?_append_right (by omega),headNone]
    simp only [Option.bind_none]
    cases found : tailEvents[id-prefixEvents.length]? with
    | none=>rfl
    | some event=>exact invisible event (List.mem_of_getElem? found)

#print axioms projected_lookup_append_of_tail_none
end PTX.Model
