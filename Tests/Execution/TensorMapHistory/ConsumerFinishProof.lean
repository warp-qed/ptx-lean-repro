import Tests.Execution.TensorMapHistory.ConsumerDataProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 4096

def consumerWaited (first second : BitVec 64) : MachineState :=
  (({consumerCopied first second with query:=4,events:=(consumerCopied first second).events++
    [controlEvent 7 .acquire (.wait ⟨.primary,.parity 0,true,none⟩)]}).write 3 (.predicate true)).advance

theorem actual_consumer_wait (first second : BitVec 64) :
    (consumerCopied first second).evalMBarrier (geometry 1) (coord 1) (memory 1)
      (consumerOracle newMap first second) barrierWait=.ok (consumerWaited first second) := by
  have access:=barrier_access
  dsimp [thread] at access
  simp [evalMBarrier,barrierWait,barrierOperand,MBarrierInstruction.formValid,
    MBarrierInstruction.tokenTargetValid,MBarrierInstruction.targetOwnerValid,
    MBarrierRecord.qualifiersValid,mbarrierAddress,memoryPointer,operand,pointerBits,bits,readOracle,
    access,barrierAccess,consumerWaited,controlEvent,barrierAddress,consumerOracle,
    consumerCopied,consumerArrived,consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,
    parameterResult,MachineState.write,MachineState.advance,MachineState.emitMemory,
    pure,bind,Except.bind,Except.pure]
  rfl

def consumerBranched (first second : BitVec 64) : MachineState := (consumerWaited first second).advance
def sharedLoad (slot : Fin 2) (dst : Register) : ScalarLoad :=
  ⟨.unsigned .w64,.sharedCTA,⟨.weak,none,.generic⟩,dst,⟨.immediate (.bits 64 (BitVec.ofNat 64 (8*slot.val))),0⟩⟩
def sharedResult (s : MachineState) (slot : Fin 2) (dst : Register) (word : BitVec 64) : MachineState :=
  ({(s.emitMemory (geometry 1) (coord 1)
    ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some (sharedAccess slot word),none⟩).advance
      with query:=s.query+1}).write dst (.bits 64 word)

theorem actual_shared_load (s : MachineState) (slot : Fin 2) (dst : Register) (word : BitVec 64)
    (O : Oracle) (answer : O s.query=.scalar (.bits 64 word)) :
    s.evalLoad (geometry 1) (coord 1) (memory 1) O (sharedLoad slot dst)=
      .ok (sharedResult s slot dst word) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 word)=some ⟨8,by decide,integerBytes 8 word⟩ := rfl
  have ha:=shared_access slot word
  dsimp [thread] at ha
  simp [evalLoad,sharedLoad,memoryPointer,pointerBits,operand,readLoadValue,readOracle,answer,
    requireLoadType,requireType,ScalarType.accepts,IntegerWidth.bits,he,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,ha,sharedResult,
    loadNextQuery,inputNextQuery,AddressModel.entryParameterAddress,
    MachineState.emitMemory,MachineState.write,pure,bind,Except.bind,Except.pure,Except.mapError]
  all_goals simp [thread,MachineState.advance]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl

def consumerFirst (first second : BitVec 64) : MachineState :=
  sharedResult (consumerBranched first second) ⟨0,by decide⟩ 1 first
def consumerSecond (first second : BitVec 64) : MachineState :=
  sharedResult (consumerFirst first second) ⟨1,by decide⟩ 2 second
def consumerInvalidated (first second : BitVec 64) : MachineState :=
  {consumerSecond first second with events:=(consumerSecond first second).events++
    [controlEvent 11 .relaxed .invalidate]}.advance

theorem actual_consumer_invalidate (first second : BitVec 64) :
    (consumerSecond first second).evalMBarrier (geometry 1) (coord 1) (memory 1)
      (consumerOracle newMap first second) barrierInval=.ok (consumerInvalidated first second) := by
  have access:=barrier_access
  dsimp [thread] at access
  simp [evalMBarrier,barrierInval,barrierOperand,MBarrierInstruction.formValid,
    MBarrierInstruction.tokenTargetValid,MBarrierInstruction.targetOwnerValid,
    MBarrierRecord.qualifiersValid,mbarrierAddress,memoryPointer,operand,pointerBits,
    access,barrierAccess,consumerInvalidated,controlEvent,barrierAddress,
    consumerSecond,consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,
    consumerArrived,consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,
    parameterResult,MachineState.write,MachineState.advance,MachineState.emitMemory,
    pure,bind,Except.bind,Except.pure]
  rfl

#print axioms actual_consumer_wait
#print axioms actual_shared_load
#print axioms actual_consumer_invalidate
end PTX.Model.Tests.TensorMapHistory
