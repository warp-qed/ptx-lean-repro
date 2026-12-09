import Common.PTX.Base.ParameterAddress
namespace PTX.Model.AddressModel

@[simp] theorem truncate64_eq (raw : BitVec 64) : AddressWidth.b64.truncate raw=raw:=by
  change BitVec.ofNat 64 (raw.toNat % 2^64)=raw
  rw [Nat.mod_eq_of_lt raw.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- Actual launch-window translation, independent of any kernel, input value,
Oracle or expected output. Used to construct cvta and descriptor accesses. -/
theorem entryParameterAddress_single_window
    (model : AddressModel) (thread : ThreadId) (window : AddressWindow)
    (windows : model.windows=[window])
    (width : model.widths.genericWidth=.b64)
    (source : window.source=.generic)
    (target : window.target=.kernelParam thread.cta.cluster.device thread.cta.cluster.grid)
    (owner : window.owner.includes thread) (offset : Nat) (within : offset<window.size) :
    model.entryParameterAddress thread .generic (window.base+BitVec.ofNat 64 offset)=
      .ok (some ⟨.kernelParam thread.cta.cluster.device thread.cta.cluster.grid,
        BitVec.ofNat 64 offset⟩):=by
  have small : window.base.toNat+offset<2^64:=by have h:=window.noWrap;omega
  have offsetSmall : offset<2^64:=by omega
  have offsetNat : (BitVec.ofNat 64 offset).toNat=offset:=Nat.mod_eq_of_lt offsetSmall
  have addressNat : (window.base+BitVec.ofNat 64 offset).toNat=window.base.toNat+offset:=by
    simp only [BitVec.toNat_add,offsetNat,Nat.mod_eq_of_lt small]
  have contains : window.contains (window.base+BitVec.ofNat 64 offset):=by
    simp only [AddressWindow.contains,addressNat]
    omega
  have aliases : model.parameterAliasWindows thread (window.base+BitVec.ofNat 64 offset)=[window]:=by
    simp [parameterAliasWindows,windows,source,target,owner,contains]
  have resolved : model.resolve thread .generic (window.base+BitVec.ofNat 64 offset)=
      some ⟨.global thread.cta.cluster.device,window.base+BitVec.ofNat 64 offset⟩:=by
    simp [resolve,AddressWidths.forSpace,width,matchingWindows,windows,
      AddressWindow.shadowsGlobal,target,directTarget]
  simp [entryParameterAddress,AddressWidths.forSpace,width,parameterAliasOfGlobal,aliases,
    resolved,unambiguousTarget,AddressWindow.translate,target,addressNat,pure,Except.pure]

/-- Forward construction for the actual cvta window lookup. The computed
address is checked against the same inverse aliasLookup relation used by reads. -/
theorem parameterToGeneric_single_window
    (model : AddressModel) (thread : ThreadId) (window : AddressWindow)
    (windows : model.windows=[window])
    (width : model.widths.genericWidth=.b64)
    (parameterWidth : model.widths.paramWidth=.b64)
    (source : window.source=.generic)
    (target : window.target=.kernelParam thread.cta.cluster.device thread.cta.cluster.grid)
    (owner : window.owner.includes thread) (offset : Nat) (within : offset<window.size) :
    ∃ converted,
      model.parameterToGeneric thread (BitVec.ofNat 64 offset)=.ok converted ∧
      converted.address=window.base+BitVec.ofNat 64 offset:=by
  have offsetSmall : offset<2^64:=by have h:=window.noWrap;omega
  have offsetNat : (BitVec.ofNat 64 offset).toNat=offset:=Nat.mod_eq_of_lt offsetSmall
  have aliasLookup:=entryParameterAddress_single_window model thread window windows width source target owner offset within
  let result : model.ParameterGenericAddress thread
      (directTarget thread .param (model.widths.paramWidth.truncate (BitVec.ofNat 64 offset))):=
    ⟨window.base+BitVec.ofNat 64 offset,by simpa [directTarget,parameterWidth] using aliasLookup⟩
  refine ⟨result,?_,rfl⟩
  simp [parameterToGeneric,windows,source,target,owner,parameterWidth,directTarget,
    offsetNat,within,aliasLookup,result,pure,Except.pure]

/-- The complete range obligation is proved from window capacity, not from
an assumption that the current candidate returns the desired descriptor. -/
theorem parameterSpanCompatible_single_window
    (model : AddressModel) (thread : ThreadId) (window : AddressWindow)
    (windows : model.windows=[window])
    (width : model.widths.genericWidth=.b64)
    (source : window.source=.generic)
    (target : window.target=.kernelParam thread.cta.cluster.device thread.cta.cluster.grid)
    (owner : window.owner.includes thread) (offset size : Nat)
    (positive : 0<size) (within : offset+size≤window.size) :
    model.parameterSpanCompatible thread .generic (window.base+BitVec.ofNat 64 offset) size=true:=by
  have first:=entryParameterAddress_single_window model thread window windows width source target owner offset (by omega)
  simp only [parameterSpanCompatible,windows,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,first]
  apply List.all_eq_true.mpr
  intro index member
  have bound : index<size:=List.mem_range.mp member
  have actual:=entryParameterAddress_single_window model thread window windows width source target owner
    (offset+index) (by omega)
  have address : (window.base+BitVec.ofNat 64 offset)+BitVec.ofNat 64 index=
      window.base+BitVec.ofNat 64 (offset+index):=by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  rw [address,actual]
  simp [BitVec.ofNat_add]

#print axioms entryParameterAddress_single_window
#print axioms parameterToGeneric_single_window
#print axioms parameterSpanCompatible_single_window
end PTX.Model.AddressModel
