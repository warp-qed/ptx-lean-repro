import Common.PTX.Base.Finite

namespace PTX.Model

theorem traverseFin_success {α ε : Type} (n : Nat)
    (action : Fin n → Except ε α) (values : Fin n → α)
    (h : traverseFin n action=.ok values) : ∀ i,action i=.ok (values i) := by
  induction n with
  | zero=>intro i;exact Fin.elim0 i
  | succ n ih=>
    cases hh : action 0 with
    | error fault=>simp [traverseFin,hh,bind,Except.bind] at h
    | ok head=>
      cases ht : traverseFin n (fun i=>action i.succ) with
      | error fault=>simp [traverseFin,hh,ht,bind,Except.bind] at h
      | ok tail=>
        have he : Fin.cases head tail=values := by simpa [traverseFin,hh,ht,bind,Except.bind,pure,Except.pure] using h
        intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · simpa only [←he,Fin.cases_zero] using hh
        · have hj:=ih (fun j=>action j.succ) tail ht j
          simpa only [←he,Fin.cases_succ] using hj

theorem traverseFin_of_success {α ε : Type} (n : Nat)
    (action : Fin n → Except ε α) (values : Fin n → α)
    (h : ∀ i,action i=.ok (values i)) : traverseFin n action=.ok values := by
  induction n with
  | zero=>
    apply congrArg Except.ok
    funext i
    exact Fin.elim0 i
  | succ n ih=>
    have ht:=ih (fun i=>action i.succ) (fun i=>values i.succ) (fun i=>h i.succ)
    simp only [traverseFin]
    rw [h ⟨0,by omega⟩]
    simp only [ht,bind,Except.bind,pure,Except.pure]
    apply congrArg Except.ok
    funext i
    exact Fin.cases rfl (fun _=>rfl) i

#print axioms traverseFin_success
#print axioms traverseFin_of_success
end PTX.Model
