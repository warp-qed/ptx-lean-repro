import Common.PTX.Semantics.Memory

namespace PTX.Model

inductive CvtaDirection where
  | toGeneric | fromGeneric
  deriving DecidableEq, Repr

/-- Non-cluster ordinary state spaces and entry parameters. Distributed
shared addressing is not silently identified with the executing CTA. -/
def ordinaryCvtaSpace : AddressSpace → Bool
  | .global | .constant | .local | .sharedCTA | .param=>true
  | .generic | .sharedCluster=>false

structure AddressConversionInstruction where
  direction : CvtaDirection
  space : AddressSpace
  width : AddressWidth
  dst : Register
  source : Operand

namespace AddressModel

/-- Ownership is part of the window conversion, not inferred merely from
the byte offset. Parameter aliases use their separate existing lookup. -/
def cvtaOrdinaryTargetSpace (thread : ThreadId) : AddressSpace → Option MemorySpace
  | .global=>some (.global thread.cta.cluster.device)
  | .constant=>some (.constant thread.cta.cluster.device)
  | .local=>some (.local thread)
  | .sharedCTA=>some (.shared thread.cta)
  | _=>none

def cvtaToGeneric (model : AddressModel) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) : Except String (BitVec 64):=do
  if space=.param then
    return (←model.parameterToGeneric thread raw).address
  let some targetSpace:=cvtaOrdinaryTargetSpace thread space
    | throw "unsupported cvta source state space"
  let some target:=model.resolve thread space raw
    | throw "ambiguous cvta source address"
  unless target.space=targetSpace do throw "cvta source has the wrong state-space owner"
  let candidates:=if space=.global then
    [target.offset].filter (fun candidate=>
      model.resolve thread .generic candidate==some target)
  else
    model.windows.filterMap fun window=>
      if window.source=.generic ∧ window.target=target.space ∧
          window.owner.includes thread ∧ target.offset.toNat<window.size then
        let generic:=window.base+target.offset
        if model.resolve thread .generic generic=some target then some generic else none
      else none
  match candidates with
  | []=>throw "no connected generic address for this state-space address"
  | first::rest=>
      unless rest.all (fun candidate=>candidate==first) do
        throw "ambiguous cvta generic representation"
      pure first

def cvtaFromGeneric (model : AddressModel) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) : Except String (BitVec 64):=do
  if space=.param then
    let some parameter←model.entryParameterAddress thread .generic raw
      | throw "generic address is outside the entry-parameter window"
    return parameter.offset
  let some targetSpace:=cvtaOrdinaryTargetSpace thread space
    | throw "unsupported cvta destination state space"
  let some target:=model.resolve thread .generic raw
    | throw "ambiguous generic cvta address"
  unless target.space=targetSpace do throw "generic address is outside the requested state-space window"
  unless model.resolve thread space target.offset=some target do
    throw "state-space cvta result does not resolve to the source object"
  pure target.offset

def convertAddress (model : AddressModel) (thread : ThreadId)
    (direction : CvtaDirection) (space : AddressSpace) (raw : BitVec 64) :
    Except String (BitVec 64):=
  match direction with
  | .toGeneric=>model.cvtaToGeneric thread space raw
  | .fromGeneric=>model.cvtaFromGeneric thread space raw

end AddressModel

namespace MachineState
/-- A pure address conversion changes one register and control counters.
It does not load data, add memory events or query an Oracle. -/
def evalAddressConversion (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : AddressConversionInstruction) : Except MachineFault MachineState:=do
  let raw←bits spec.width.bits (←s.operand geometry thread spec.source)
  let converted←(environment.addressing.convertAddress (geometry.threadId thread)
    spec.direction spec.space (raw.setWidth 64)).mapError MachineFault.memory
  unless converted.toNat<2^spec.width.bits do
    throw (.memory "cvta result does not fit the declared result width")
  pure (s.advance.write spec.dst (.bits spec.width.bits (converted.setWidth spec.width.bits)))
end MachineState
end PTX.Model
