import Kernels.HopperMatmul.SourceWgmmaBaseProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_wgmma_points_parameter_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (slot : ParameterSlot) (value : Scalar)
    (encoded : EncodedScalar) (size : encoded.size=slotSize slot) :
    sourceWgmmaPoints (parameterResult p thread state slot value encoded size).events=
      sourceWgmmaPoints state.events := by
  simp [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    sourceWgmmaPoints,sourceWgmmaPoint?]

theorem complete_parameter_source_wgmma_points (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → sourceWgmmaPoints (runState p profile thread O count).events=[] := by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq,source_wgmma_points_parameter_result]
    exact ih (by omega)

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

theorem PrefillData.source_wgmma_points {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {entry final : MachineState}
    (data : PrefillData p thread O entry final) :
    sourceWgmmaPoints final.events=sourceWgmmaPoints entry.events := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · rw [source_wgmma_points_after_tma p thread O _ _ _ db1.evaluation,
      source_wgmma_points_after_tma p thread O _ _ _ da1.evaluation,source_wgmma_points_expect,
      source_wgmma_points_after_tma p thread O _ _ _ db0.evaluation,
      source_wgmma_points_after_tma p thread O _ _ _ da0.evaluation,source_wgmma_points_expect]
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
theorem EntrySnapshot.source_wgmma_points {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle}
    (snapshot : EntrySnapshot p profile thread O) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    sourceWgmmaPoints snapshot.ready.events=[] := by
  rw [EntrySnapshot.ready,source_wgmma_points_loop_ready,snapshot.prefillData.source_wgmma_points,
    source_wgmma_points_prefill_entry,complete_parameter_source_wgmma_points p profile thread O steps complete 4 (by decide)]

#print axioms source_wgmma_points_parameter_result
#print axioms complete_parameter_source_wgmma_points
#print axioms source_wgmma_points_prefill_entry
#print axioms source_wgmma_points_expect
#print axioms PrefillData.source_wgmma_points
#print axioms source_wgmma_points_loop_ready
#print axioms EntrySnapshot.source_wgmma_points
end HopperMatmul
