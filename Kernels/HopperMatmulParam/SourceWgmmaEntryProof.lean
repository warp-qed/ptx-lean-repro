import Kernels.HopperMatmulParam.SourceWgmmaBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_wgmma_points_fixed_entry (p : Params) (thread : ThreadCoord (geometry p)) :
    sourceWgmmaPoints (fixedEntry p thread).events=[]:=by
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial,
    sourceWgmmaPoints,sourceWgmmaPoint?]

theorem source_wgmma_points_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    sourceWgmmaPoints (prefillEntry p thread state).events=sourceWgmmaPoints state.events := by
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,
      initResult,afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.advance,MachineState.write,
      sourceWgmmaPoints,List.filterMap_append,sourceWgmmaPoint?]

theorem source_wgmma_points_expect (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (state : MachineState) :
    sourceWgmmaPoints (expectResult p thread stage state).events=sourceWgmmaPoints state.events := by
  simp [expectResult,MachineState.advance,sourceWgmmaPoints,sourceWgmmaPoint?]

theorem PrefillData.source_wgmma_points {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {entry final : MachineState}
    (data : PrefillData p initial thread O entry final) :
    sourceWgmmaPoints final.events=sourceWgmmaPoints entry.events := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · rw [source_wgmma_points_after_tma p initial thread O _ _ _ db1.evaluation,
      source_wgmma_points_after_tma p initial thread O _ _ _ da1.evaluation,source_wgmma_points_expect,
      source_wgmma_points_after_tma p initial thread O _ _ _ db0.evaluation,
      source_wgmma_points_after_tma p initial thread O _ _ _ da0.evaluation,source_wgmma_points_expect]
  · rw [equal]

theorem source_wgmma_points_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    sourceWgmmaPoints (loopReady p thread state).events=sourceWgmmaPoints state.events := by
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  change sourceWgmmaPoints (((loopInitPrefix state 5).emitKinds (geometry p) thread [_]).advance).events=_
  simp only [MachineState.advance,MachineState.emitKinds,source_wgmma_points_append]
  simp [sourceWgmmaPoints,sourceWgmmaPoint?,frame]

/-- Entry/preload/fence/barrier paths contain no WGMMA issue. Both producer
and consumer start the actual loop with an empty issue projection. -/
theorem EntrySnapshot.source_wgmma_points {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : EntrySnapshot p initial profile thread O) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    sourceWgmmaPoints snapshot.ready.events=[] := by
  have fixed:=actual_fixed_entry p profile initial matrixA matrixB pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameterClock : (runState p profile initial thread O 4).instruction=5:=by rw [fixed];rfl
  have parameterPC : (runState p profile initial thread O 4).pc=4:=by rw [fixed];rfl
  rw [EntrySnapshot.ready,source_wgmma_points_loop_ready,snapshot.prefillData.source_wgmma_points,
    source_wgmma_points_prefill_entry,fixed,source_wgmma_points_fixed_entry p thread]

#print axioms source_wgmma_points_fixed_entry
#print axioms source_wgmma_points_prefill_entry
#print axioms source_wgmma_points_expect
#print axioms PrefillData.source_wgmma_points
#print axioms source_wgmma_points_loop_ready
#print axioms EntrySnapshot.source_wgmma_points
end HopperMatmulParam
