import Kernels.HopperMatmulParam.SourceWgmmaEntryProof
import Kernels.HopperMatmulParam.SourceArrivalLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Here the counter-test trace's clock is the real WGMMA issue instruction.
SourceIterationTrace itself constrains only the actual loop-test sequence. -/
def sourceComputePoint (p : Params) (thread : ThreadCoord (geometry p))
    (iteration : SourceIteration) : ProgramPoint :=
  ⟨(geometry p).threadId thread,iteration.2,0,0⟩

theorem source_wgmma_points_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) :
    sourceWgmmaPoints (refillDispatch counter tripCount producer state).events=
      sourceWgmmaPoints state.events := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.advance,MachineState.write]

theorem RefillData.source_wgmma_points {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final) :
    sourceWgmmaPoints final.events=sourceWgmmaPoints entry.events := by
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · rw [source_wgmma_points_after_tma p initial thread O _ _ _ dataB.evaluation,
      source_wgmma_points_after_tma p initial thread O _ _ _ dataA.evaluation,
      firstEq,source_wgmma_points_expect,source_wgmma_points_refill_dispatch]
  · rw [finalEq,source_wgmma_points_refill_dispatch]

theorem IterationSnapshot.source_wgmma_points {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) :
    sourceWgmmaPoints snapshot.final.events=sourceWgmmaPoints entry.events++
      [sourceComputePoint p thread (counter,(descriptorPrefix counter snapshot.computed.waited 5).instruction)] := by
  have events : snapshot.final.events=snapshot.refilled.events := by
    cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write]
  rw [events,snapshot.refillData.source_wgmma_points,snapshot.computed.source_wgmma_points]
  rfl

/-- Exactly one actual WGMMA issue per actual source iteration. No phantom
issue is admitted from TMA, failed polls, refills or source control records. -/
theorem LoopTrace.source_wgmma_log {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    ∃ log : List SourceIteration,SourceIterationTrace tripCount counter log ∧
      sourceWgmmaPoints final.events=sourceWgmmaPoints entry.events++log.map (sourceComputePoint p thread) := by
  induction trace with
  | @finish index counter entry snapshot exit=>
    let instruction:=(descriptorPrefix counter snapshot.computed.waited 5).instruction
    exact ⟨[(counter,instruction)],.finish counter instruction exit,by
      simpa [instruction] using snapshot.source_wgmma_points⟩
  | @advance index counter entry snapshot again count final tail ih=>
    obtain ⟨log,tests,events⟩:=ih
    let instruction:=(descriptorPrefix counter snapshot.computed.waited 5).instruction
    refine ⟨(counter,instruction)::log,.advance counter instruction again tests,?_⟩
    rw [events,snapshot.source_wgmma_points]
    simp only [List.map_cons,List.append_assoc,List.singleton_append]
    rfl

/-- T=0 still executes the source's initial do-while iteration. No source
path is discarded to force a positive intended launch parameter. -/
theorem SourceIterationTrace.from_zero_length {tripCount : BitVec 32} {log : List SourceIteration}
    (trace : SourceIterationTrace tripCount 0 log) : log.length=max 1 tripCount.toNat := by
  by_cases positive : 0 < tripCount.toNat
  · have length:=trace.length (by simpa using positive)
    simpa [max_eq_right (show 1≤tripCount.toNat by omega)] using length
  · have zero : tripCount.toNat=0 := by omega
    cases trace with
    | finish counter instruction exit=>simp [zero]
    | advance counter instruction again rest=>
      have impossible:=(loop_flag_nat 0 tripCount).mp again
      rw [zero] at impossible
      omega

theorem SourceIterationTrace.from_zero_counter_at {tripCount : BitVec 32} {log : List SourceIteration}
    (trace : SourceIterationTrace tripCount 0 log) :
    ∀ i (bound : i < log.length),(log[i]'bound).1.toNat=i := by
  by_cases positive : 0 < tripCount.toNat
  · simpa using trace.counter_at (by simpa using positive)
  · have zero : tripCount.toNat=0 := by omega
    cases trace with
    | finish counter instruction exit=>
      intro i bound
      have indexZero : i=0 := by simpa using bound
      subst i
      rfl
    | advance counter instruction again rest=>
      have impossible:=(loop_flag_nat 0 tripCount).mp again
      rw [zero] at impossible
      omega

#print axioms source_wgmma_points_refill_dispatch
#print axioms RefillData.source_wgmma_points
#print axioms IterationSnapshot.source_wgmma_points
#print axioms LoopTrace.source_wgmma_log
#print axioms SourceIterationTrace.from_zero_length
#print axioms SourceIterationTrace.from_zero_counter_at
end HopperMatmulParam
