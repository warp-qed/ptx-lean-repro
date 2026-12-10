import Common.PTX.Observation.Observation
import Common.PTX.Syntax.Admission

namespace PTX.Model

/-- The physical entry-parameter allocation belongs to this launch even
when its address can also be reached through a generic/global ABI alias. -/
def KernelLaunch.entryParameterByte (kernel : KernelLaunch) (byte : PhysicalByte) : Prop :=
  ∃ offset, kernel.memory.layout
    ⟨.kernelParam kernel.geometry.launch.device kernel.geometry.launch.grid,offset⟩=some byte

/-- Provenance of an actual tensormap-proxy operation from an immutable
entry object. This records the checked input reader and the same full
128-byte access constructor as the interpreter, including ABI aliases.
It does not constrain an Oracle or assert the result of a matrix operation. -/
def KernelLaunch.EntryTensorMapOperation (kernel : KernelLaunch)
    (operation : MemoryOperation SymbolicByte) : Prop :=
  ∃ (thread : ThreadCoord kernel.geometry) (raw : BitVec 64) (address : ByteAddress)
    (map : TensorMap2D) (payload : EncodedScalar) (access : MemoryAccess SymbolicByte),
    address.space=.kernelParam kernel.geometry.launch.device kernel.geometry.launch.grid ∧
    kernel.memory.addressing.entryParameterAddress (kernel.geometry.threadId thread)
      .generic raw=.ok (some address) ∧
    EntryParameters.readTensorMap kernel.memory.entryParameters address=some (map,payload) ∧
    MachineState.makeMemoryAccess kernel.memory (kernel.geometry.threadId thread) .generic raw
      ⟨128,by decide,fun i=>.tensorMapFragment map i⟩ 64=.ok access ∧
    operation=⟨.gpuThread (kernel.geometry.threadId thread),.load,
      ⟨.weak,none,.tensormap⟩,some access,none⟩

/-- A property to prove about the unchanged operational execution, rather
than an execution filter or a replacement for Consistent. Every tensormap
read has checked immutable-entry provenance; no actual write changes this
launch's parameter allocation. Other data/async operations are unchanged. -/
def ExecutionCandidate.ImmutableEntryTensorMaps {kernel : KernelLaunch}
    (e : ExecutionCandidate kernel) : Prop :=
  ∀ event∈e.events,∀ operation,event.memory?=some operation →
    (operation.attributes.proxy=.tensormap → kernel.EntryTensorMapOperation operation) ∧
    (∀ access,operation.write=some access → ∀ byte value,
      access.atPhysical kernel.memory.layout byte value → ¬kernel.entryParameterByte byte)

theorem KernelLaunch.EntryTensorMapOperation.fixed_input {kernel : KernelLaunch}
    {operation : MemoryOperation SymbolicByte} (source : kernel.EntryTensorMapOperation operation) :
    ∃ (thread : ThreadCoord kernel.geometry) (raw : BitVec 64) (map : TensorMap2D),
      ∀ oracle query,MachineState.readTensorMapInput kernel.memory (kernel.geometry.threadId thread)
        oracle query .generic raw=.ok (map,query) := by
  obtain ⟨thread,raw,address,map,payload,access,space,resolved,input,made,equal⟩:=source
  exact ⟨thread,raw,map,fun oracle query=>
    MachineState.readTensorMapInput_fixed _ _ oracle query _ _ address map payload resolved input⟩

#print axioms KernelLaunch.EntryTensorMapOperation.fixed_input
end PTX.Model
