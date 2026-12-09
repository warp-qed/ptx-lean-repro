import Common.PTX.Semantics.Addressing
namespace PTX.Model.AddressModel

/-- ISA9.4 §§5.1.6,6.4.1.1: entry-parameter windows are within global,
not generic windows that shadow global. This lookup recognizes the parameter
OBJECT without changing the event's generic/global resolved memory space. -/
def parameterAliasWindows (model : AddressModel) (thread : ThreadId)
    (address : BitVec 64) : List AddressWindow:=
  model.windows.filter fun window=>
    (match window.target with | .kernelParam ..=>true | _=>false) &&
    window.source==.generic && decide (window.owner.includes thread) && decide (window.contains address)

/-- Look up an already resolved global address, without truncating it a
second time through a different state-space width. -/
def parameterAliasOfGlobal (model : AddressModel) (thread : ThreadId)
    (address : BitVec 64) : Except String (Option ByteAddress):=do
  match model.parameterAliasWindows thread address with
  | []=>pure none
  | aliases=>
    unless model.resolve thread .generic address=some ⟨.global thread.cta.cluster.device,address⟩ do
      throw "entry parameter alias is not inside the generic global window"
    let some target:=unambiguousTarget aliases address
      | throw "ambiguous entry parameter alias"
    unless target.space=.kernelParam thread.cta.cluster.device thread.cta.cluster.grid do
      throw "entry parameter alias belongs to another launch"
    pure (some target)

/-- Some means an actual entry-parameter address; none means ordinary storage.
Conflicting aliases, foreign launch ownership and windows outside generic
 global storage are errors, never a fallback to an Oracle answer. -/
def entryParameterAddress (model : AddressModel) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) : Except String (Option ByteAddress):=do
  match space with
  | .param=>pure (some (directTarget thread .param ((model.widths.forSpace .param).truncate raw)))
  | .generic | .global=>
      model.parameterAliasOfGlobal thread ((model.widths.forSpace space).truncate raw)
  | _=>pure none

/-- A single scalar/transport event must use one contiguous immutable input
object or ordinary storage for its ENTIRE byte span. A partial alias overlap,
conflicting window or discontinuous parameter mapping is unsupported and
rejected, rather than allowing an Oracle answer for immutable bytes. Existing
address-space, no-wrap and allocation checks remain separate obligations. -/
def parameterSpanCompatible (model : AddressModel) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (size : Nat) : Bool:=
  if model.windows.isEmpty then true else
    match space with
    | .generic | .global=>
      match model.entryParameterAddress thread space raw with
      | .error _=>false
      | .ok first=>
        (List.range size).all fun index=>
          let expected:=first.map fun address=>
            ByteAddress.mk address.space (address.offset+BitVec.ofNat 64 index)
          match model.entryParameterAddress thread space (raw+BitVec.ofNat 64 index) with
          | .ok actual=>actual==expected
          | .error _=>false
    | _=>true

@[simp] theorem parameterSpanCompatible_without_windows (widths : AddressWidths)
    (thread : ThreadId) (space : AddressSpace) (raw : BitVec 64) (size : Nat) :
    (AddressModel.mk widths []).parameterSpanCompatible thread space raw size=true:=rfl

theorem entryParameterAddress_explicit (model : AddressModel) (thread : ThreadId) (raw : BitVec 64) :
    model.entryParameterAddress thread .param raw=
      .ok (some ⟨.kernelParam thread.cta.cluster.device thread.cta.cluster.grid,
        model.widths.paramWidth.truncate raw⟩):=rfl

theorem entryParameterAddress_generic_without_windows (widths : AddressWidths)
    (thread : ThreadId) (raw : BitVec 64) :
    (AddressModel.mk widths []).entryParameterAddress thread .generic raw=.ok none:=rfl

theorem entryParameterAddress_global_without_windows (widths : AddressWidths)
    (thread : ThreadId) (raw : BitVec 64) :
    (AddressModel.mk widths []).entryParameterAddress thread .global raw=.ok none:=rfl

/-- An address produced by cvta.param comes with the checked inverse mapping,
not an arbitrary cast or an assumed correspondence. -/
structure ParameterGenericAddress (model : AddressModel) (thread : ThreadId) (parameter : ByteAddress) where
  address : BitVec 64
  resolves : model.entryParameterAddress thread .generic address=.ok (some parameter)

/-- Compute the generic address from actual launch window metadata. The
window base is never invented from a kernel constant or an expected output.
Multiple different answers indicate unsupported/ambiguous launch metadata. -/
def parameterToGeneric (model : AddressModel) (thread : ThreadId) (raw : BitVec 64) :
    Except String (ParameterGenericAddress model thread
      (directTarget thread .param (model.widths.paramWidth.truncate raw))):=do
  let parameter:=directTarget thread .param (model.widths.paramWidth.truncate raw)
  let candidates:=model.windows.filterMap fun window=>
    if window.source=.generic ∧ window.target=parameter.space ∧
        window.owner.includes thread ∧ parameter.offset.toNat<window.size then
      let generic:=window.base+parameter.offset
      if resolved : model.entryParameterAddress thread .generic generic=.ok (some parameter) then
        some (ParameterGenericAddress.mk generic resolved)
      else none
    else none
  match candidates with
  | []=>throw "no connected generic address for this kernel parameter"
  | first::rest=>
      unless rest.all (fun candidate=>candidate.address==first.address) do
        throw "ambiguous cvta.param generic address"
      pure first

end PTX.Model.AddressModel
