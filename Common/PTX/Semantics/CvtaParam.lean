import Common.PTX.Semantics.Memory
namespace PTX.Model

/-- The entry-parameter-to-generic cvta forms needed for by-value objects.
Other address-conversion forms are not silently represented by this type. -/
structure CvtaParamInstruction where
  width : AddressWidth
  dst : Register
  source : Operand

namespace MachineState
/-- Convert an actual parameter-space address through the launch's window.
No memory value is loaded and no Oracle query/event is manufactured. -/
def evalCvtaParam (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : CvtaParamInstruction) : Except MachineFault MachineState:=do
  let raw←bits spec.width.bits (←s.operand geometry thread spec.source)
  let converted←(environment.addressing.parameterToGeneric (geometry.threadId thread)
    (raw.setWidth 64)).mapError MachineFault.memory
  unless converted.address.toNat<2^spec.width.bits do
    throw (.memory "generic kernel parameter address does not fit cvta result width")
  pure (s.advance.write spec.dst (.bits spec.width.bits (converted.address.setWidth spec.width.bits)))
end MachineState
end PTX.Model
