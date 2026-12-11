import Frontend.NativeExecutionFrameRules
import Common.Proof.Execution.State.AtomicDataRules

namespace PTX.Model.Source

/-- Preserve the actual old-value Oracle, operands, encoded read/write facets,
parameter write protection and exact next state of a successful scalar RMW.
This does not add an atomicity axiom or assume a desired old value. -/
theorem NativeMemoryExtends.atomicData {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (oracle : Oracle)
    (spec : ScalarAtomic) (data : MachineState.AtomicData)
    (valid : data.valid s next geometry thread before oracle spec) :
    data.valid s next geometry thread after oracle spec := by
  obtain ⟨pointer,answer,oldTyped,operand,argumentTyped,replacement,result,oldBytes,newBytes,
    read,write,space,writeCheck,proxy,formed,state⟩ := valid
  exact ⟨pointer,answer,oldTyped,operand,argumentTyped,replacement,result,oldBytes,newBytes,
    extension.memoryAccess _ _ _ _ _ _ read,
    extension.memoryAccess _ _ _ _ _ _ write,
    space,by simpa only [extension.parameterWriteCheck] using writeCheck,proxy,formed,state⟩

theorem NativeMemoryExtends.evalAtomic {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (oracle : Oracle)
    (spec : ScalarAtomic) (success : s.evalAtomic geometry thread before oracle spec=.ok next) :
    s.evalAtomic geometry thread after oracle spec=.ok next := by
  obtain ⟨data,valid⟩ := MachineState.evalAtomic_data_provenance s next geometry thread before oracle spec success
  exact MachineState.evalAtomic_of_data s next geometry thread after oracle spec data
    (extension.atomicData s next geometry thread oracle spec data valid)

/-- Both actual RMW facets retain their complete physical-byte/value relations.
Global atomic/coherence/causality constraints remain obligations of the one
unified candidate model; no consistency transfer is assumed here. -/
theorem NativeMemoryExtends.atomicData_physical_iff {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (oracle : Oracle)
    (spec : ScalarAtomic) (data : MachineState.AtomicData)
    (valid : data.valid s next geometry thread before oracle spec)
    (byte : PhysicalByte) (value : SymbolicByte) :
    (data.read.atPhysical before.layout byte value ↔ data.read.atPhysical after.layout byte value) ∧
    (data.write.atPhysical before.layout byte value ↔ data.write.atPhysical after.layout byte value) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,read,write,_⟩ := valid
  exact ⟨extension.memoryAccess_physical_iff _ _ _ _ _ _ read byte value,
    extension.memoryAccess_physical_iff _ _ _ _ _ _ write byte value⟩

#print axioms NativeMemoryExtends.atomicData
#print axioms NativeMemoryExtends.evalAtomic
#print axioms NativeMemoryExtends.atomicData_physical_iff
end PTX.Model.Source
