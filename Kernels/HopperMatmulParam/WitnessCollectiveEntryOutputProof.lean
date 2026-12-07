import Kernels.HopperMatmulParam.WitnessSelectedCollectiveLogProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def matrixEntryCollectiveEvent (p : Params) (thread : ThreadCoord (geometry p)) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,prefillSteps p thread+6,0,0⟩,.wgmmaControl ⟨23,.fence⟩⟩

theorem collective_fixed_entry_projection (p : Params) (thread : ThreadCoord (geometry p)) :
    wgmmaControlEvents (fixedEntry p thread).events = [] := by
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial,
    wgmmaControlEvents,Event.wgmmaControlOnly?]

theorem collective_prefill_entry_projection (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    wgmmaControlEvents (prefillEntry p thread state).events = wgmmaControlEvents state.events := by
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,
      initResult,afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.advance,MachineState.write,
      wgmmaControlEvents,List.filterMap_append,Event.wgmmaControlOnly?]

theorem PrefillData.collective_projection
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {entry final : MachineState} (data : PrefillData p initial thread O entry final) :
    wgmmaControlEvents final.events = wgmmaControlEvents entry.events := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · rw [MachineState.evalTma2D_wgmma_control_projection _ _ _ _ _ _ _ db1.evaluation,
      MachineState.evalTma2D_wgmma_control_projection _ _ _ _ _ _ _ da1.evaluation,
      collective_expect_projection,
      MachineState.evalTma2D_wgmma_control_projection _ _ _ _ _ _ _ db0.evaluation,
      MachineState.evalTma2D_wgmma_control_projection _ _ _ _ _ _ _ da0.evaluation,
      collective_expect_projection]
  · rw [equal]

theorem collective_loop_ready_projection (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    wgmmaControlEvents (loopReady p thread state).events =
      wgmmaControlEvents state.events ++ [initializationFenceEvent p thread state] := by
  have frame := (loop_init_frame state 5 (by decide)).2.2.2.2
  change wgmmaControlEvents (((loopInitPrefix state 5).emitKinds (geometry p) thread [_]).advance).events = _
  simp [MachineState.advance,MachineState.emitKinds,wgmmaControlEvents,List.filterMap_append,
    Event.wgmmaControlOnly?,frame,initializationFenceEvent,initializationFencePoint]

theorem collective_entry_projection
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p initial profile thread (e.execution.oracle thread)) :
    wgmmaControlEvents snapshot.ready.events = [matrixEntryCollectiveEvent p thread] := by
  have fixed := actual_fixed_entry p profile initial a b pre thread (e.execution.oracle thread)
  change runState p profile initial thread (e.execution.oracle thread) 4 = fixedEntry p thread at fixed
  have clock := entry_fence_instruction p profile initial e.execution (kernel_admitted p profile initial) thread snapshot
  have readyPC := snapshot.readyPC
  change (loopInitPrefix snapshot.prefill 5).pc+1 = 24 at readyPC
  have inputPC : (loopInitPrefix snapshot.prefill 5).pc = 23 := by omega
  change wgmmaControlEvents (loopReady p thread snapshot.prefill).events = _
  rw [collective_loop_ready_projection,PrefillData.collective_projection snapshot.prefillData,
    collective_prefill_entry_projection,fixed,collective_fixed_entry_projection,List.nil_append]
  unfold initializationFenceEvent matrixEntryCollectiveEvent
  change [(⟨.program (initializationFencePoint p thread snapshot.prefill),.wgmmaControl
    ⟨(loopInitPrefix snapshot.prefill 5).pc,.fence⟩⟩ : Event SymbolicByte)] = _
  rw [inputPC]
  have pointEq : initializationFencePoint p thread snapshot.prefill =
      ⟨(geometry p).threadId thread,prefillSteps p thread+6,0,0⟩ := by
    unfold initializationFencePoint at clock ⊢
    dsimp only at clock
    rw [clock]
  rw [pointEq]

theorem collective_write_result_projection (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) :
    wgmmaControlEvents (RealMemory.writeResult (geometry p) thread state access).events =
      wgmmaControlEvents state.events := by
  simp [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance,
    wgmmaControlEvents,Event.wgmmaControlOnly?]

theorem StoreTrace.collective_projection
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    wgmmaControlEvents final.events = wgmmaControlEvents entry.events := by
  induction trace with
  | empty => rfl
  | write tail bound access valid ih => exact (collective_write_result_projection p thread _ access).trans ih

theorem collective_exit_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    wgmmaControlEvents (exitState p thread state).events = wgmmaControlEvents state.events := by
  simp [exitState,MachineState.advance,wgmmaControlEvents,Event.wgmmaControlOnly?]

#print axioms collective_entry_projection
end HopperMatmulParam.Witness
