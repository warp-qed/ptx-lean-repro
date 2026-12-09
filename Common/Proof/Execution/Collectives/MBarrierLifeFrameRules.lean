import Common.PTX.MemoryModel.Protocols.MBarrierLife

namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem lifeFrame_bind_success {α β : Type} (input : Except MBarrierLifeFault α)
    (action : α → Except MBarrierLifeFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

private theorem lifeFrame_error_bind {α β : Type} (fault : MBarrierLifeFault)
    (action : α → Except MBarrierLifeFault β) :
    (Except.error fault >>= action)=.error fault := rfl

private theorem lifeFrame_throw {α : Type} (fault : MBarrierLifeFault) :
    (throw fault : Except MBarrierLifeFault α)=.error fault := rfl

/-- The existing lifecycle changes epoch only on invalidate. This inversion
lemma adds no transition rule and no assumption about a selected phase. -/
theorem MBarrierLife.apply_epoch_of_no_invalidation (life next : MBarrierLife)
    (phase : Nat) (operation : MBarrierOperation)
    (notInvalid : operation≠.invalidate)
    (success : life.apply phase operation=.ok next) :
    next.epoch=life.epoch := by
  cases operation with
  | invalidate=>exact False.elim (notInvalid rfl)
  | «initialize» layout count | update operation token | wait wait=>
    unfold MBarrierLife.apply at success
    repeat' first
      | contradiction
      | simp only [lifeFrame_error_bind,lifeFrame_throw] at success
      | obtain ⟨value,result,success⟩:=lifeFrame_bind_success _ _ _ success
      | split at success
    all_goals simp only [pure,Except.pure,Except.ok.injEq] at success
    all_goals cases success
    all_goals rfl

#print axioms MBarrierLife.apply_epoch_of_no_invalidation
end PTX.Model
