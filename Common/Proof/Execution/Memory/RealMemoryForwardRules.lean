import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.RealMemoryRules
namespace PTX.Model.RealMemory
set_option maxHeartbeats 3000000

theorem actual_load (G : LaunchGeometry) (t : ThreadCoord G) (memory : MemoryEnvironment)
    (O : Oracle) (s : MachineState) (dst : Register) (address : MemoryOperand)
    (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte)
    (pointer : s.memoryPointer G t address=.ok raw)
    (ordinary : memory.addressing.entryParameterAddress (G.threadId t) .global raw=.ok none)
    (answer : O s.query=.scalar (.real .f32 value))
    (valid : MachineState.makeMemoryAccess memory (G.threadId t) .global raw
      ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access) :
    s.evalLoad G t memory O (load dst address)=.ok (readResult G t s dst value access) := by
  simp only [MachineState.evalLoad,load]
  rw [pointer]
  simp [load,MachineState.readLoadValue,MachineState.loadNextQuery,pointer,ordinary,MachineState.inputNextQuery,MachineState.readOracle,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
    encodeMemoryValue,FloatFormat.bytes,valid,answer,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,readResult,pure,bind,Except.bind,Except.pure,Except.mapError]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl

theorem actual_store (G : LaunchGeometry) (t : ThreadCoord G) (memory : MemoryEnvironment)
    (s : MachineState) (operand : Operand) (address : MemoryOperand)
    (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte)
    (pointer : s.memoryPointer G t address=.ok raw)
    (valueHere : s.operand G t operand=.ok (.real .f32 value))
    (valid : MachineState.makeMemoryAccess memory (G.threadId t) .global raw
      ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access)
    (writable : ordinaryStoreWritable access.footprint.space=true)
    (parametersWritable : MachineState.checkEntryParameterWrite memory (G.threadId t) access.footprint=.ok ()) :
    s.evalStore G t memory (store operand address)=.ok (writeResult G t s access) := by
  have typed : MachineState.requireTransferType (.float .f32) (.real .f32 value)=.ok (.real .f32 value):=rfl
  have encoded : encodeMemoryValue (.float .f32) (.real .f32 value)=
      some (⟨4,by decide,realBytes .f32 value⟩ : EncodedScalar):=rfl
  simp only [MachineState.evalStore,store,pointer,bind,Except.bind,valueHere,typed,encoded,Except.pure]
  simp [valid,writable,parametersWritable,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    writeResult,pure,bind,Except.bind,Except.pure,Except.mapError]

#print axioms actual_load
#print axioms actual_store
end PTX.Model.RealMemory
