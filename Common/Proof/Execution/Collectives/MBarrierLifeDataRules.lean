import Common.PTX.MemoryModel.Protocols.MBarrierLife

namespace PTX.Model
set_option maxHeartbeats 4000000

/-- Actual count-state provenance of an accepted update transition. Reports
and epoch remain in the original returned state; this only extracts its
active count state and the successful original count update. -/
theorem MBarrierLife.apply_update_data (life next : MBarrierLife) (phase : Nat)
    (operation : MBarrierCountUpdate) (token : Option (BitVec 64))
    (success : life.apply phase (.update operation token)=.ok next) :
    ∃ state result,life.active=some state ∧ state.update operation=.ok result ∧
      next.active=some result := by
  cases active : life.active with
  | none=>
    simp [MBarrierLife.apply,active,throw,throwThe] at success
  | some state=>
    cases updated : state.update operation with
    | error fault=>
      simp [MBarrierLife.apply,active,updated,Except.mapError,bind,Except.bind] at success
    | ok result=>
      refine ⟨state,result,rfl,updated,?_⟩
      simp only [MBarrierLife.apply,active,updated,Except.mapError,
        bind,Except.bind,pure,Except.pure,Except.ok.injEq] at success
      cases success
      rfl

theorem MBarrierLife.apply_initialize_data (life next : MBarrierLife) (phase : Nat)
    (layout : MBarrierLayout) (count : Nat)
    (success : life.apply phase (.initialize layout count)=.ok next) :
    ∃ state,life.active=none ∧ MBarrierCounts.initialize layout count=.ok state ∧
      next.active=some state := by
  cases active : life.active with
  | some old=>
    simp [MBarrierLife.apply,active,throw,throwThe] at success
  | none=>
    cases initialized : MBarrierCounts.initialize layout count with
    | error fault=>
      simp [MBarrierLife.apply,active,initialized,Except.mapError,bind,Except.bind] at success
    | ok state=>
      refine ⟨state,rfl,rfl,?_⟩
      simp only [MBarrierLife.apply,active,initialized,Except.mapError,
        bind,Except.bind,pure,Except.pure,Except.ok.injEq] at success
      cases success
      rfl

#print axioms MBarrierLife.apply_update_data
#print axioms MBarrierLife.apply_initialize_data
end PTX.Model
