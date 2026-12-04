import Kernels.HopperMatmul.SourceCtaBaseProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_cta_points_parameter_result (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (slot : ParameterSlot)
    (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot) :
    sourceCtaPoints returning (parameterResult p thread state slot value encoded size).events=
      sourceCtaPoints returning state.events := by
  simp [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    sourceCtaPoints,sourceCta?]

theorem complete_parameter_source_cta_points (returning : Bool) (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → sourceCtaPoints returning (runState p profile thread O count).events=[] := by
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
    rw [runNext,nextEq,source_cta_points_parameter_result]
    exact ih (by omega)

/-- Arrival and return projections identify the same actual first CTA
invocation, despite different producer/nonproducer prefix lengths. -/
theorem source_cta_points_prefill_entry (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (state : MachineState) :
    sourceCtaPoints returning (prefillEntry p thread state).events=
      sourceCtaPoints returning state.events++
        [sourceCtaPoint p thread (firstBarrierState p thread state).instruction] := by
  cases returning <;> cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,
      initResult,afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.advance,MachineState.write,
      sourceCtaPoints,List.filterMap_append,sourceCta?,sourceCtaPoint,Nat.add_assoc] <;> rfl

theorem source_cta_points_expect (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (stage : Fin 2) (state : MachineState) :
    sourceCtaPoints returning (expectResult p thread stage state).events=sourceCtaPoints returning state.events := by
  simp [expectResult,MachineState.advance,sourceCtaPoints,sourceCta?]

theorem PrefillData.source_cta_points {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {entry final : MachineState}
    (data : PrefillData p thread O entry final) (returning : Bool) :
    sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · rw [source_cta_points_after_tma returning p thread O _ _ _ db1.evaluation,
      source_cta_points_after_tma returning p thread O _ _ _ da1.evaluation,source_cta_points_expect,
      source_cta_points_after_tma returning p thread O _ _ _ db0.evaluation,
      source_cta_points_after_tma returning p thread O _ _ _ da0.evaluation,source_cta_points_expect]
  · rw [equal]

theorem source_cta_points_loop_ready (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (state : MachineState) :
    sourceCtaPoints returning (loopReady p thread state).events=sourceCtaPoints returning state.events := by
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  change sourceCtaPoints returning (((loopInitPrefix state 5).emitKinds (geometry p) thread [_]).advance).events=_
  simp only [MachineState.advance,MachineState.emitKinds,source_cta_points_append]
  simp [sourceCtaPoints,sourceCta?,frame]

theorem EntrySnapshot.source_cta_points {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle}
    (snapshot : EntrySnapshot p profile thread O) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) (returning : Bool) :
    sourceCtaPoints returning snapshot.ready.events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)] := by
  have parameters:=complete_parameter_prefix p profile thread O steps complete 4 (by decide)
  have frame:=first_barrier_frame p thread (runState p profile thread O 4) parameters.1
  have clock : (firstBarrierState p thread (runState p profile thread O 4)).instruction=
      firstBarrierSteps p thread+1 := by
    rw [frame.2.2.2,parameters.2.2.2.1]
    unfold firstBarrierSteps
    cases producerFlag p thread <;> rfl
  rw [EntrySnapshot.ready,source_cta_points_loop_ready,snapshot.prefillData.source_cta_points returning,
    source_cta_points_prefill_entry,complete_parameter_source_cta_points returning p profile thread O steps complete 4 (by decide),
    clock,List.nil_append]

#print axioms source_cta_points_parameter_result
#print axioms complete_parameter_source_cta_points
#print axioms source_cta_points_prefill_entry
#print axioms source_cta_points_expect
#print axioms PrefillData.source_cta_points
#print axioms source_cta_points_loop_ready
#print axioms EntrySnapshot.source_cta_points
end HopperMatmul
