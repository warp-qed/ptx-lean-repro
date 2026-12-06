import Kernels.HopperMatmulParam.SourceCtaBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_cta_points_fixed_entry (returning : Bool) (p : Params) (thread : ThreadCoord (geometry p)) :
    sourceCtaPoints returning (fixedEntry p thread).events=[]:=by
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial,
    sourceCtaPoints,sourceCta?]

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

theorem PrefillData.source_cta_points {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {entry final : MachineState}
    (data : PrefillData p initial thread O entry final) (returning : Bool) :
    sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · rw [source_cta_points_after_tma returning p initial thread O _ _ _ db1.evaluation,
      source_cta_points_after_tma returning p initial thread O _ _ _ da1.evaluation,source_cta_points_expect,
      source_cta_points_after_tma returning p initial thread O _ _ _ db0.evaluation,
      source_cta_points_after_tma returning p initial thread O _ _ _ da0.evaluation,source_cta_points_expect]
  · rw [equal]

theorem source_cta_points_loop_ready (returning : Bool) (p : Params)
    (thread : ThreadCoord (geometry p)) (state : MachineState) :
    sourceCtaPoints returning (loopReady p thread state).events=sourceCtaPoints returning state.events := by
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  change sourceCtaPoints returning (((loopInitPrefix state 5).emitKinds (geometry p) thread [_]).advance).events=_
  simp only [MachineState.advance,MachineState.emitKinds,source_cta_points_append]
  simp [sourceCtaPoints,sourceCta?,frame]

theorem EntrySnapshot.source_cta_points {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : EntrySnapshot p initial profile thread O) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) (returning : Bool) :
    sourceCtaPoints returning snapshot.ready.events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)] := by
  have fixed:=actual_fixed_entry p profile initial matrixA matrixB pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameterClock : (runState p profile initial thread O 4).instruction=5:=by rw [fixed];rfl
  have parameterPC : (runState p profile initial thread O 4).pc=4:=by rw [fixed];rfl
  have frame:=first_barrier_frame p thread (runState p profile initial thread O 4) parameterPC
  have clock : (firstBarrierState p thread (runState p profile initial thread O 4)).instruction=
      firstBarrierSteps p thread+1 := by
    rw [frame.2.2.2,parameterClock]
    unfold firstBarrierSteps
    cases producerFlag p thread <;> rfl
  rw [fixed] at clock
  rw [EntrySnapshot.ready,source_cta_points_loop_ready,snapshot.prefillData.source_cta_points returning,
    source_cta_points_prefill_entry,fixed,source_cta_points_fixed_entry returning p thread,
    clock,List.nil_append]

#print axioms source_cta_points_fixed_entry
#print axioms source_cta_points_prefill_entry
#print axioms source_cta_points_expect
#print axioms PrefillData.source_cta_points
#print axioms source_cta_points_loop_ready
#print axioms EntrySnapshot.source_cta_points
end HopperMatmulParam
