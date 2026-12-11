import Tests.Execution.TensorMapHistory.AccessProof
import Common.Proof.Execution.Memory.OrdinaryInputRules
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 4096

def consumerStart : MachineState := MachineState.initial (geometry 1) (coord 1)
def consumerParameter : MachineState := parameterResult consumerStart 1 ⟨0,by decide⟩ 0
def consumerAcquired : MachineState :=
  {consumerParameter with events:=consumerParameter.events++
    [(⟨.program ⟨thread 1,2,0,0⟩,.proxyFence
      ⟨.generic,.tensormap,.acquire,some .gpu,.global 0,some (descriptorAccess newMap).footprint⟩⟩ : Event SymbolicByte)]}.advance
def barrierAddress : ByteAddress := ⟨.shared (thread 1).cta,128⟩
def controlEvent (instruction : Nat) (semantics : MemorySemantics)
    (operation : MBarrierOperation) : Event SymbolicByte :=
  ⟨.program ⟨thread 1,instruction,0,0⟩,.mbarrier ⟨barrierAddress,semantics,.cta,operation⟩⟩
def consumerInitialized : MachineState :=
  {consumerAcquired with events:=consumerAcquired.events++
    [controlEvent 3 .relaxed (.initialize .v0 1)]}.advance
def consumerAsyncFence : MachineState :=
  {consumerInitialized with events:=consumerInitialized.events++
    [(⟨.program ⟨thread 1,4,0,0⟩,.proxyFence (asyncProxyFence .sharedCTA (thread 1))⟩ : Event SymbolicByte)]}.advance
def consumerArrived : MachineState :=
  {consumerAsyncFence with events:=consumerAsyncFence.events++
    [controlEvent 5 .release (.update (.arrive 1 false 16 false) none)]}.advance

theorem actual_consumer_acquire :
    consumerParameter.evalProxyFence (geometry 1) (coord 1) (memory 1)
      (.tensormapAcquire .gpu ⟨.register 0,0⟩)=.ok consumerAcquired := by
  have access:=descriptor_payload_access 1 true 1 (by decide) (by decide) (fun _=>.bits 0)
  dsimp [thread] at access
  simp [evalProxyFence,proxyFenceRecord,memoryPointer,operand,pointerBits,
    consumerParameter,parameterResult,parameterPointer,MachineState.write,MachineState.advance,
    MachineState.emitMemory,put,access,consumerAcquired,descriptorAccess,descriptorPayloadAccess,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_consumer_init (O : Oracle) :
    consumerAcquired.evalMBarrier (geometry 1) (coord 1) (memory 1) O barrierInit=
      .ok consumerInitialized := by
  have access:=barrier_access
  dsimp [thread] at access
  simp [evalMBarrier,barrierInit,barrierOperand,MBarrierInstruction.formValid,
    MBarrierInstruction.tokenTargetValid,MBarrierInstruction.targetOwnerValid,
    MBarrierRecord.qualifiersValid,mbarrierAddress,memoryPointer,operand,pointerBits,uint32Operand,bits,
    access,barrierAccess,consumerInitialized,controlEvent,barrierAddress,
    consumerAcquired,consumerParameter,parameterResult,MachineState.write,MachineState.advance,MachineState.emitMemory,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_consumer_async_fence :
    consumerInitialized.evalProxyFence (geometry 1) (coord 1) (memory 1) (.async .sharedCTA)=
      .ok consumerAsyncFence := rfl

theorem actual_consumer_arrive (O : Oracle) :
    consumerAsyncFence.evalMBarrier (geometry 1) (coord 1) (memory 1) O barrierArrive=
      .ok consumerArrived := by
  have access:=barrier_access
  dsimp [thread] at access
  simp [evalMBarrier,barrierArrive,barrierOperand,MBarrierInstruction.formValid,
    MBarrierInstruction.tokenTargetValid,MBarrierInstruction.targetOwnerValid,
    MBarrierRecord.qualifiersValid,mbarrierAddress,memoryPointer,operand,pointerBits,uint32Operand,bits,
    access,barrierAccess,consumerArrived,controlEvent,barrierAddress,
    consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,parameterResult,
    MachineState.write,MachineState.advance,MachineState.emitMemory,pure,bind,Except.bind,Except.pure]
  rfl

theorem consumer_run_before_tma (profile : MachineProfile) (O : Oracle) :
    MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) O 5=
      consumerArrived := by
  have first : MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) O 1=
      consumerParameter := by
    change (match consumerStart.evalLoad (geometry 1) (coord 1) (memory 1) O
      ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,0,⟨.immediate (.bits 64 (parameterOffset ⟨0,by decide⟩)),0⟩⟩ with
      | .ok next=>next | .error fault=>{consumerStart with status:=.fault fault})=_
    rw [actual_parameter_load]
    rfl
  have second : MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) O 2=
      consumerAcquired := by
    rw [MachineState.run,first]
    change (match consumerParameter.evalProxyFence (geometry 1) (coord 1) (memory 1)
      (.tensormapAcquire .gpu ⟨.register 0,0⟩) with
      | .ok next=>next | .error fault=>{consumerParameter with status:=.fault fault})=_
    rw [actual_consumer_acquire]
  have third : MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) O 3=
      consumerInitialized := by
    rw [MachineState.run,second]
    change (match consumerAcquired.evalMBarrier (geometry 1) (coord 1) (memory 1) O barrierInit with
      | .ok next=>next | .error fault=>{consumerAcquired with status:=.fault fault})=_
    rw [actual_consumer_init]
  have fourth : MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) O 4=
      consumerAsyncFence := by
    rw [MachineState.run,third]
    change (match consumerInitialized.evalProxyFence (geometry 1) (coord 1) (memory 1) (.async .sharedCTA) with
      | .ok next=>next | .error fault=>{consumerInitialized with status:=.fault fault})=_
    rw [actual_consumer_async_fence]
  rw [MachineState.run,fourth]
  change (match consumerAsyncFence.evalMBarrier (geometry 1) (coord 1) (memory 1) O barrierArrive with
      | .ok next=>next | .error fault=>{consumerAsyncFence with status:=.fault fault})=_
  rw [actual_consumer_arrive]

#print axioms actual_consumer_acquire
#print axioms consumer_run_before_tma
end PTX.Model.Tests.TensorMapHistory
