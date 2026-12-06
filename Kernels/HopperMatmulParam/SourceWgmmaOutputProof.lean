import Kernels.HopperMatmulParam.SourceWgmmaLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_wgmma_points_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) :
    sourceWgmmaPoints (RealMemory.writeResult (geometry p) thread state access).events=
      sourceWgmmaPoints state.events := by
  simp [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance,
    sourceWgmmaPoints,sourceWgmmaPoint?]

theorem StoreTrace.source_wgmma_points {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    sourceWgmmaPoints final.events=sourceWgmmaPoints entry.events := by
  induction trace with
  | empty=>rfl
  | write tail bound access valid ih=>
    exact (source_wgmma_points_write_result p thread _ access).trans ih

theorem source_wgmma_points_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    sourceWgmmaPoints (exitState p thread state).events=sourceWgmmaPoints state.events := by
  simp [exitState,MachineState.advance,sourceWgmmaPoints,sourceWgmmaPoint?]

theorem RawExecutionSnapshot.source_wgmma_log {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ∃ log : List SourceIteration,SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      sourceWgmmaPoints snapshot.output.final.events=log.map (sourceComputePoint p thread) := by
  obtain ⟨log,tests,loop⟩:=snapshot.loopTrace.source_wgmma_log
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  refine ⟨log,tests,?_⟩
  change sourceWgmmaPoints (exitState p thread snapshot.output.written).events=_
  rw [source_wgmma_points_exit,snapshot.output.trace.source_wgmma_points,address,loop,
    snapshot.entry.source_wgmma_points matrixA matrixB pre steps complete,List.nil_append]

/-- Complete source projection retains every actual WGMMA point, with a
counter-test trace for the actual loaded T. No assumptions about desired
parameter values, zero-based collective generations or memory laws appear. -/
theorem complete_thread_source_wgmma_log (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ∃ (tripCount : BitVec 32) (log : List SourceIteration),
      SourceIterationTrace tripCount 0 log ∧
      sourceWgmmaPoints (runState p profile initial thread O steps).events=
        log.map (sourceComputePoint p thread) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread O steps complete
  obtain ⟨log,tests,events⟩:=snapshot.source_wgmma_log matrixA matrixB pre complete
  rw [←snapshot.completedRun] at events
  exact ⟨snapshot.entry.tripCount,log,tests,events⟩

theorem complete_source_wgmma_point_emitter
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (thread : ThreadCoord (geometry p))
    (O : Oracle) (steps : Nat) (complete : (runState p profile initial thread O steps).status=.exited)
    (point : ProgramPoint)
    (member : point∈sourceWgmmaPoints (runState p profile initial thread O steps).events) :
    point.thread=(geometry p).threadId thread ∧ point.slot=0 ∧ point.phase=0 := by
  obtain ⟨tripCount,log,tests,events⟩:=complete_thread_source_wgmma_log p profile initial matrixA matrixB pre thread O steps complete
  rw [events] at member
  obtain ⟨iteration,here,rfl⟩:=List.mem_map.mp member
  exact ⟨rfl,rfl,rfl⟩

theorem RawExecutionSnapshot.source_wgmma_count
    {p : Params} {initial : InitialMemory} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    (sourceWgmmaPoints snapshot.output.final.events).length=max 1 snapshot.entry.tripCount.toNat := by
  obtain ⟨log,tests,events⟩:=snapshot.source_wgmma_log matrixA matrixB pre complete
  rw [events,List.length_map]
  exact tests.from_zero_length

#print axioms source_wgmma_points_write_result
#print axioms StoreTrace.source_wgmma_points
#print axioms source_wgmma_points_exit
#print axioms RawExecutionSnapshot.source_wgmma_log
#print axioms complete_thread_source_wgmma_log
#print axioms complete_source_wgmma_point_emitter
#print axioms RawExecutionSnapshot.source_wgmma_count
end HopperMatmulParam
