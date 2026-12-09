import Common.PTX.Semantics.Memory
namespace PTX.Model.MachineState
private theorem forM_except_unit {α : Type} (items : List α)
    (step : α → Except MachineFault PUnit)
    (success : ∀ item∈items,step item=.ok ()) :
    (forM items step)=.ok () := by
  induction items with
  | nil=>rfl
  | cons item rest ih=>
    simpa only [List.forM_cons,success item (by simp),bind,Except.bind] using
      ih (fun value member=>success value (List.mem_cons_of_mem _ member))

/-- Positive write permission is derived from every actual byte's checked
alias classification. Immutable launch aliases remain read-only. -/
theorem checkEntryParameterWrite_global_of_no_alias
    (environment : MemoryEnvironment) (thread : ThreadId)
    (footprint : Footprint) (device : Nat) (space : footprint.space=.global device)
    (ordinary : ∀ index,index<footprint.size →
      environment.addressing.parameterAliasOfGlobal thread
        (footprint.base+BitVec.ofNat 64 index)=.ok none) :
    checkEntryParameterWrite environment thread footprint=.ok () := by
  simp only [checkEntryParameterWrite,space]
  apply forM_except_unit
  intro index member
  have here:=ordinary index (List.mem_range.mp member)
  simp [here,Except.mapError,bind,Except.bind,pure,Except.pure]

#print axioms checkEntryParameterWrite_global_of_no_alias
end PTX.Model.MachineState
