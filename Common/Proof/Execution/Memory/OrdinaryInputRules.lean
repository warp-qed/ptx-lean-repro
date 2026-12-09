import Common.PTX.Semantics.Memory
namespace PTX.Model.AddressModel
@[simp] theorem entryParameterAddress_global_of_no_windows (model : AddressModel)
    (thread : ThreadId) (raw : BitVec 64) (empty : model.windows=[]) :
    model.entryParameterAddress thread .global raw=.ok none:=by
  simp [entryParameterAddress,parameterAliasOfGlobal,parameterAliasWindows,empty,pure,Except.pure]
@[simp] theorem entryParameterAddress_generic_of_no_windows (model : AddressModel)
    (thread : ThreadId) (raw : BitVec 64) (empty : model.windows=[]) :
    model.entryParameterAddress thread .generic raw=.ok none:=by
  simp [entryParameterAddress,parameterAliasOfGlobal,parameterAliasWindows,empty,pure,Except.pure]
end PTX.Model.AddressModel
namespace PTX.Model.MachineState
private theorem forM_ok_unit {α : Type} (xs : List α) :
    (forM xs (fun _=>Except.ok () : α → Except MachineFault PUnit))=.ok ():=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simpa only [List.forM_cons,bind,Except.bind] using ih
@[simp] theorem inputNextQuery_ordinary (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (query : Nat)
    (ordinary : environment.addressing.entryParameterAddress thread space raw=.ok none) :
    inputNextQuery environment thread space raw query=query+1:=by
  simp [inputNextQuery,ordinary]
/-- Empty alias metadata gives the original ordinary read-only-space check.
This proves compatibility from actual launch metadata, without any Pre change. -/
@[simp] theorem checkEntryParameterWrite_no_windows (environment : MemoryEnvironment)
    (thread : ThreadId) (footprint : Footprint) (empty : environment.addressing.windows=[]) :
    checkEntryParameterWrite environment thread footprint=
      match footprint.space with
      | .kernelParam ..=>.error (.memory "kernel launch parameters are read-only")
      | _=>.ok ():=by
  cases kind : footprint.space <;>
    simp [checkEntryParameterWrite,kind,AddressModel.parameterAliasOfGlobal,
      AddressModel.parameterAliasWindows,empty,pure,Except.pure,bind,Except.bind,Except.mapError,forM_ok_unit,throw,throwThe]
  all_goals rfl
end PTX.Model.MachineState
