import Common.PTX.Semantics.MmaMachine
import Mathlib.Data.List.Nodup

namespace PTX.Model.MachineState
private theorem registerFold_unchanged {ι : Type} (keys : List ι)
    (destination : ι → Register) (values : ι → Scalar) (s : MachineState) (r : Register)
    (unchanged : ∀ i ∈ keys,destination i≠r) :
    ((keys.foldl (fun state i=>state.write (destination i) (values i)) s).registers r)=s.registers r := by
  induction keys generalizing s with
  | nil=>rfl
  | cons i rest ih=>
    change ((rest.foldl (fun state i=>state.write (destination i) (values i))
      (s.write (destination i) (values i))).registers r)=s.registers r
    rw [ih _ (fun j hj=>unchanged j (List.mem_cons_of_mem i hj))]
    simp [write,PTX.put,Ne.symm (unchanged i (List.mem_cons_self))]

private theorem registerFold_value {ι : Type} [DecidableEq ι] (keys : List ι)
    (destination : ι → Register) (values : ι → Scalar) (s : MachineState)
    (distinct : keys.Nodup) (injective : Function.Injective destination)
    (target : ι) (member : target ∈ keys) :
    ((keys.foldl (fun state i=>state.write (destination i) (values i)) s).registers (destination target))=
      some (values target) := by
  induction keys generalizing s with
  | nil=>cases member
  | cons i rest ih=>
    obtain ⟨hnot,hnodup⟩:=List.nodup_cons.mp distinct
    change ((rest.foldl (fun state i=>state.write (destination i) (values i))
      (s.write (destination i) (values i))).registers (destination target))=_
    by_cases he : i=target
    · subst target
      rw [registerFold_unchanged rest destination values _ (destination i) (by
        intro j hj hji
        have eq:=injective hji
        subst j
        exact hnot hj)]
      simp [write,PTX.put]
    · apply ih _ hnodup
      rcases List.mem_cons.mp member with h | h
      · exact False.elim (he h.symm)
      · exact h

theorem writeRegisters_lookup (s : MachineState) (n : Nat)
    (destination : Fin n → Register) (values : Fin n → Scalar)
    (distinct : ((List.finRange n).map destination).Nodup) (i : Fin n) :
    (s.writeRegisters n destination values).registers (destination i)=some (values i) := by
  have hinj : Function.Injective destination := by
    intro a b h
    exact (List.nodup_map_iff_inj_on (List.nodup_finRange n)).mp distinct a
      (by simp) b (by simp) h
  exact registerFold_value (List.finRange n) destination values s
    (List.nodup_finRange n) hinj i (by simp)

#print axioms writeRegisters_lookup
end PTX.Model.MachineState

namespace PTX.Model.MachineState
theorem writeRegisters_events (s : MachineState) (n : Nat) (destination : Fin n → Register)
    (values : Fin n → Scalar) : (s.writeRegisters n destination values).events=s.events := by
  unfold writeRegisters
  generalize List.finRange n=registers
  induction registers generalizing s with
  | nil=>rfl
  | cons i rest ih=>exact ih (s.write (destination i) (values i))

#print axioms writeRegisters_events
end PTX.Model.MachineState
