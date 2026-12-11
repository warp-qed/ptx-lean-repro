import Tests.Execution.TensorMapHistory.ConsumerControlProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 4096

def sourceAccess (offset : Fin 2) (word : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,BitVec.ofNat 64 (1024+8*offset.val),8,by decide,
    by have h:=offset.isLt;change (1024+8*offset.val)%2^64+8≤2^64;omega⟩,integerBytes 8 word⟩

theorem source_access (offset : Fin 2) (word : BitVec 64) :
    makeMemoryAccess (memory 1) (thread 1) .global (BitVec.ofNat 64 (1024+8*offset.val))
      ⟨8,by decide,integerBytes 8 word⟩ 8=.ok (sourceAccess offset word) := by
  apply makeMemoryAccess_of_valid (hinput:=by rfl) _ _ _ _ _ 8
    ⟨.global 0,BitVec.ofNat 64 (1024+8*offset.val)⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      AddressModel.truncate64_eq,thread,geometry,coord,LaunchGeometry.threadId]
  · decide
  · fin_cases offset <;> decide
  · fin_cases offset <;> decide
  · intro i
    fin_cases offset <;> fin_cases i <;>
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
        AddressModel.truncate64_eq,Footprint.byteAt,thread,geometry,coord,LaunchGeometry.threadId]
  · intro i
    fin_cases offset <;> fin_cases i <;> simp [memory,Footprint.byteAt]

@[simp] theorem ordinary_bytes_input (issuer : ThreadId) (O : Oracle) (q : Nat) (raw : BitVec 64)
    (size : Nat) (positive : 0<size) :
    readMemoryBytes (memory 1) issuer O q .global raw size positive=
      (readOracleBytes O q size positive).map (fun payload=>(payload,q+1)) :=
  readMemoryBytes_ordinary _ _ _ _ _ _ _ _ (by rfl)

@[simp] theorem ordinary_map_input (issuer : ThreadId) (O : Oracle) (q : Nat) (raw : BitVec 64) :
    readTensorMapInput (memory 1) issuer O q .generic raw=
      (readTensorMap2D O q).map (fun map=>(map,q+1)) :=
  readTensorMapInput_ordinary _ _ _ _ _ _ (by rfl)

def consumerEffects (first second : BitVec 64) : List (Event SymbolicByte) :=
  [⟨.asynchronous (thread 1) 6 0 1,
      .memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some (sourceAccess ⟨0,by decide⟩ first),none⟩⟩,
   ⟨.asynchronous (thread 1) 6 0 2,
      .memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess ⟨0,by decide⟩ first)⟩⟩,
   ⟨.asynchronous (thread 1) 6 0 3,
      .memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some (sourceAccess ⟨1,by decide⟩ second),none⟩⟩,
   ⟨.asynchronous (thread 1) 6 0 4,
      .memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess ⟨1,by decide⟩ second)⟩⟩]
def descriptorEvent : Event SymbolicByte :=
  ⟨.asynchronous (thread 1) 6 1 0,
    .memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,some (descriptorAccess newMap),none⟩⟩
def consumerCopied (first second : BitVec 64) : MachineState :=
  {consumerArrived with query:=3,events:=(consumerArrived.events ++ tma2DEvents (thread 1) 6 barrierAddress newMap descriptorEvent (consumerEffects first second))}.advance

theorem actual_consumer_elements (first second : BitVec 64) :
    consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1)
      (consumerOracle newMap first second) tmaSpec newMap 0 0 0 1=
      .ok (3,consumerEffects first second) := by
  have s0:=source_access ⟨0,by decide⟩ first
  have s1:=source_access ⟨1,by decide⟩ second
  have d0:=shared_access ⟨0,by decide⟩ first
  have d1:=shared_access ⟨1,by decide⟩ second
  dsimp [thread] at s0 s1 d0 d1
  simp [tma2DElements,tmaElementStep,List.foldlM_cons,List.foldlM_nil,List.range_succ,
    newMap,oldMap,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,
    TensorMap2D.sourceByte,TensorMap2D.sharedByte,swizzle16,Swizzle16Mode.sourceMask,
    tmaSpec,consumerOracle,readOracleBytes,ordinary_bytes_input,Except.map,
    s0,s1,d0,d1,consumerEffects,
    consumerArrived,consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,
    consumerStart,MachineState.initial,parameterResult,MachineState.write,MachineState.advance,MachineState.emitMemory,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_consumer_tma (first second : BitVec 64) :
    consumerArrived.evalTma2D (geometry 1) (coord 1) (memory 1)
      (consumerOracle newMap first second) tmaSpec=.ok (consumerCopied first second) := by
  have destination : (memory 1).addressing.resolve ((geometry 1).threadId (coord 1)) .sharedCTA 0=
      some ⟨.shared (thread 1).cta,0⟩ := rfl
  have elements:=actual_consumer_elements first second
  have barrier:=barrier_access
  have descriptor:=descriptor_access 1 true 64 (by decide) (by decide) newMap
  dsimp [thread] at barrier destination
  dsimp [thread,tensorMapObjectBytes,newMap,oldMap] at descriptor
  dsimp [newMap,oldMap,tmaSpec,barrierOperand,consumerArrived,consumerAsyncFence,consumerInitialized,
    consumerAcquired,consumerParameter,consumerStart,MachineState.initial,parameterResult,parameterPointer,
    MachineState.advance,MachineState.emitMemory,MachineState.write,thread,descriptorAccess,descriptorPayloadAccess,put] at elements
  simp [evalTma2D,ordinary_map_input,readTensorMap2D,Except.map,consumerOracle,
    tmaSpec,barrierOperand,destination,newMap,oldMap,TensorElementType.transportSupported,TensorElementType.bytes,TensorMap2D.valid,
    memoryPointer,operand,pointerBits,bits,mbarrierAddress,tensorMapRead,MBarrierInstruction.targetOwnerValid,
    thread,barrierAccess,descriptorAccess,descriptorPayloadAccess,barrier,descriptor,elements,consumerCopied,descriptorEvent,barrierAddress,
    consumerArrived,consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,
    consumerStart,MachineState.initial,parameterResult,parameterPointer,MachineState.write,MachineState.advance,MachineState.emitMemory,put,
    pure,bind,Except.bind,Except.pure]

#print axioms actual_consumer_elements
#print axioms actual_consumer_tma
end PTX.Model.Tests.TensorMapHistory
