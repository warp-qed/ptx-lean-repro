import Kernels.HopperMatmulParam.SourceCtaEntryProof
import Kernels.HopperMatmulParam.SourceWgmmaLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_cta_points_refill_dispatch (returning : Bool) (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) :
    sourceCtaPoints returning (refillDispatch counter tripCount producer state).events=
      sourceCtaPoints returning state.events := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.advance,MachineState.write]

theorem RefillData.source_cta_points {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final) (returning : Bool) :
    sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events := by
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · rw [source_cta_points_after_tma returning p initial thread O _ _ _ dataB.evaluation,
      source_cta_points_after_tma returning p initial thread O _ _ _ dataA.evaluation,
      firstEq,source_cta_points_expect,source_cta_points_refill_dispatch]
  · rw [finalEq,source_cta_points_refill_dispatch]

theorem IterationSnapshot.source_cta_points {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) (returning : Bool) :
    sourceCtaPoints returning snapshot.final.events=sourceCtaPoints returning entry.events++
      [sourceCtaPoint p thread (snapshot.computed.issued.instruction+2)] := by
  have events : snapshot.final.events=snapshot.refilled.events := by
    cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write]
  rw [events,snapshot.refillData.source_cta_points returning,snapshot.computed.source_cta_points returning]

/-- Exactly one full-CTA invocation per actual iteration, including its paired return.
TMA, polling and refill operations contribute no additional CTA invocation. -/
theorem LoopTrace.source_cta_log {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) (returning : Bool) :
    ∃ log : List SourceIteration,SourceIterationTrace tripCount counter log ∧
      sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events++log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
  induction trace with
  | @finish index counter entry snapshot exit=>
    let instruction:=snapshot.computed.issued.instruction+2
    exact ⟨[(counter,instruction)],.finish counter instruction exit,by
      simpa [instruction] using snapshot.source_cta_points returning⟩
  | @advance index counter entry snapshot again count final tail ih=>
    obtain ⟨log,tests,events⟩:=ih
    let instruction:=snapshot.computed.issued.instruction+2
    refine ⟨(counter,instruction)::log,.advance counter instruction again tests,?_⟩
    rw [events,snapshot.source_cta_points returning]
    simp only [List.map_cons,List.append_assoc,List.singleton_append]
    rfl


#print axioms source_cta_points_refill_dispatch
#print axioms RefillData.source_cta_points
#print axioms IterationSnapshot.source_cta_points
#print axioms LoopTrace.source_cta_log
end HopperMatmulParam
