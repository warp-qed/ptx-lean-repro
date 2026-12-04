import Kernels.HopperMatmul.SourceCtaLoopProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_cta_points_write_result (returning : Bool) (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) :
    sourceCtaPoints returning (RealMemory.writeResult (geometry p) thread state access).events=
      sourceCtaPoints returning state.events := by
  simp [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance,
    sourceCtaPoints,sourceCta?]

theorem StoreTrace.source_cta_points {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) (returning : Bool) :
    sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events := by
  induction trace with
  | empty=>rfl
  | write tail bound access valid ih=>
    exact (source_cta_points_write_result returning p thread _ access).trans ih

theorem source_cta_points_exit (returning : Bool) (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    sourceCtaPoints returning (exitState p thread state).events=sourceCtaPoints returning state.events := by
  simp [exitState,MachineState.advance,sourceCtaPoints,sourceCta?]

theorem RawExecutionSnapshot.source_cta_log {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) (returning : Bool) :
    ∃ log : List SourceIteration,SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      sourceCtaPoints returning snapshot.output.final.events=
        [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
  obtain ⟨log,tests,loop⟩:=snapshot.loopTrace.source_cta_log returning
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  refine ⟨log,tests,?_⟩
  change sourceCtaPoints returning (exitState p thread snapshot.output.written).events=_
  rw [source_cta_points_exit,snapshot.output.trace.source_cta_points returning,address,loop,
    snapshot.entry.source_cta_points steps complete returning]

/-- Every actual CTA invocation is either the initial prefill barrier or
the one paired barrier in an actual source iteration. -/
theorem complete_thread_source_cta_log (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) (returning : Bool) :
    ∃ (tripCount : BitVec 32) (log : List SourceIteration),
      SourceIterationTrace tripCount 0 log ∧
      sourceCtaPoints returning (runState p profile thread O steps).events=
        [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  obtain ⟨log,tests,events⟩:=snapshot.source_cta_log complete returning
  rw [←snapshot.completedRun] at events
  exact ⟨snapshot.entry.tripCount,log,tests,events⟩

theorem RawExecutionSnapshot.source_cta_count
    {p : Params} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) (returning : Bool) :
    (sourceCtaPoints returning snapshot.output.final.events).length=1+max 1 snapshot.entry.tripCount.toNat := by
  obtain ⟨log,tests,events⟩:=snapshot.source_cta_log complete returning
  simp only [events,List.length_append,List.length_singleton,List.length_map,tests.from_zero_length]

#print axioms source_cta_points_write_result
#print axioms StoreTrace.source_cta_points
#print axioms source_cta_points_exit
#print axioms RawExecutionSnapshot.source_cta_log
#print axioms complete_thread_source_cta_log
#print axioms RawExecutionSnapshot.source_cta_count
end HopperMatmul
