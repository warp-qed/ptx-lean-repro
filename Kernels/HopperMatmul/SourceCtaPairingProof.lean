import Kernels.HopperMatmul.SourceCtaClockProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The two projections are obtained from the same actual source path.
This proves arrival-to-return presence, which is not itself a field of the
generic return-to-arrival protocol. -/
theorem LoopTrace.source_cta_projections_equal {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p profile thread O tripCount producer index counter entry count final)
    (initial : sourceCtaPoints true entry.events=sourceCtaPoints false entry.events) :
    sourceCtaPoints true final.events=sourceCtaPoints false final.events := by
  induction trace with
  | finish snapshot exit=>
    rw [snapshot.source_cta_points true,snapshot.source_cta_points false,initial]
  | advance snapshot again tail ih=>
    apply ih
    rw [snapshot.source_cta_points true,snapshot.source_cta_points false,initial]

theorem RawExecutionSnapshot.source_cta_projections_equal
    {p : Params} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    sourceCtaPoints true snapshot.output.final.events=sourceCtaPoints false snapshot.output.final.events := by
  have entry : sourceCtaPoints true snapshot.entry.ready.events=
      sourceCtaPoints false snapshot.entry.ready.events := by
    rw [snapshot.entry.source_cta_points steps complete true,
      snapshot.entry.source_cta_points steps complete false]
  have loop:=snapshot.loopTrace.source_cta_projections_equal entry
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  change sourceCtaPoints true (exitState p thread snapshot.output.written).events=
    sourceCtaPoints false (exitState p thread snapshot.output.written).events
  rw [source_cta_points_exit,source_cta_points_exit,
    snapshot.output.trace.source_cta_points true,snapshot.output.trace.source_cta_points false,address]
  exact loop

theorem complete_source_cta_projections_equal
    (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (steps : Nat) (complete : (runState p profile thread O steps).status=.exited) :
    sourceCtaPoints true (runState p profile thread O steps).events=
      sourceCtaPoints false (runState p profile thread O steps).events := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.source_cta_projections_equal complete

theorem complete_source_cta_metadata
    (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (steps : Nat) (complete : (runState p profile thread O steps).status=.exited)
    (returning : Bool) (point : ProgramPoint) (use : BarrierUse)
    (member : (point,use)∈sourceCtaPoints returning (runState p profile thread O steps).events) :
    point.thread=(geometry p).threadId thread ∧ point.slot=0 ∧ point.phase=0 ∧
      use=⟨0,none,true⟩ := by
  obtain ⟨tripCount,log,tests,events⟩:=complete_thread_source_cta_log p profile thread O steps complete returning
  rw [events] at member
  rcases List.mem_append.mp member with initial | iteration
  · have same:=List.mem_singleton.mp initial
    cases same
    exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨iteration,here,same⟩:=List.mem_map.mp iteration
    cases same
    exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms LoopTrace.source_cta_projections_equal
#print axioms RawExecutionSnapshot.source_cta_projections_equal
#print axioms complete_source_cta_projections_equal
#print axioms complete_source_cta_metadata
end HopperMatmul
