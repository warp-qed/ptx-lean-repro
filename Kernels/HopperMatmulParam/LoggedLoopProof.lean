import Kernels.HopperMatmulParam.SourceMatrixDotProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof-only annotation of the existing actual LoopTrace. Each source
tag retains its exact interpreter snapshot and consecutive state boundary. -/
inductive LoggedLoopTrace (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (tripCount : BitVec 32) (producer : Bool) :
    Nat → BitVec 32 → MachineState → Nat → MachineState → List SourceIteration → Prop where
  | finish {index counter entry}
      (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
      (exit : loopFlag counter tripCount=false) :
      LoggedLoopTrace p initial profile thread O tripCount producer index counter entry
        snapshot.steps snapshot.final [(counter,snapshot.ctaClock)]
  | advance {index counter entry}
      (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
      (again : loopFlag counter tripCount=true) {count final log}
      (tail : LoggedLoopTrace p initial profile thread O tripCount producer
        (index+snapshot.steps) (nextCounter counter) snapshot.final count final log) :
      LoggedLoopTrace p initial profile thread O tripCount producer index counter entry
        (count+snapshot.steps) final ((counter,snapshot.ctaClock)::log)

theorem LoopTrace.with_source_log
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    ∃ log,LoggedLoopTrace p initial profile thread O tripCount producer index counter entry count final log := by
  induction trace with
  | finish snapshot exit=>exact ⟨_,.finish snapshot exit⟩
  | advance snapshot again tail ih=>
    obtain ⟨log,annotated⟩:=ih
    exact ⟨_,.advance snapshot again annotated⟩

theorem LoggedLoopTrace.projection
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState} {log : List SourceIteration}
    (trace : LoggedLoopTrace p initial profile thread O tripCount producer index counter entry count final log) :
    SourceIterationTrace tripCount counter log ∧
      ∀ returning,sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
  induction trace with
  | finish snapshot exit=>
    refine ⟨.finish _ _ exit,?_⟩
    intro returning
    simpa only [List.map_cons,List.map_nil,List.singleton_append,IterationSnapshot.ctaClock]
      using snapshot.source_cta_points returning
  | advance snapshot again tail ih=>
    refine ⟨.advance _ _ again ih.1,?_⟩
    intro returning
    rw [ih.2 returning,snapshot.source_cta_points returning]
    simp only [List.map_cons,List.append_assoc,List.singleton_append,IterationSnapshot.ctaClock]

theorem source_zero_logs_equal_of_cta_projection
    (p : Params) (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32)
    (first last : List SourceIteration)
    (firstTrace : SourceIterationTrace tripCount 0 first)
    (lastTrace : SourceIterationTrace tripCount 0 last)
    (projected : first.map (fun iteration=>sourceCtaPoint p thread iteration.2)=
      last.map (fun iteration=>sourceCtaPoint p thread iteration.2)) : first=last := by
  have length : first.length=last.length := by
    have equal:=congrArg List.length projected
    simpa only [List.length_map] using equal
  apply List.ext_getElem length
  intro i firstBound lastBound
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    exact (firstTrace.from_zero_counter_at i firstBound).trans
      (lastTrace.from_zero_counter_at i lastBound).symm
  · have atIndex:=congrArg (fun entries=>entries[i]?) projected
    simp only [List.getElem?_map,List.getElem?_eq_getElem firstBound,
      List.getElem?_eq_getElem lastBound,Option.map_some] at atIndex
    exact congrArg (fun point=>point.1.instruction) (Option.some.inj atIndex)

theorem RawExecutionSnapshot.logged_source
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (source : SourceThreadInventory p profile initial e thread) :
    LoggedLoopTrace p initial profile thread (e.execution.oracle thread)
      p.slices (producerFlag p thread) (prefillSteps p thread+6) 0 snapshot.entry.ready
        snapshot.loopCount snapshot.loopFinal source.log := by
  have original:=(snapshot.entry.fixed_inputs p initial profile a b pre thread (e.execution.oracle thread)).2.2.2
  have rawTrace:=snapshot.loopTrace
  rw [original] at rawTrace
  obtain ⟨log,annotated⟩:=rawTrace.with_source_log
  have actual:=annotated.projection
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  have projected : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
    change sourceCtaPoints false (runState p profile initial thread (e.execution.oracle thread)
      (e.execution.steps thread)).events=_
    rw [snapshot.completedRun]
    change sourceCtaPoints false (exitState p thread snapshot.output.written).events=_
    rw [source_cta_points_exit,snapshot.output.trace.source_cta_points false,address,actual.2 false,
      snapshot.entry.source_cta_points a b pre _ (complete thread) false]
  have maps := List.append_cancel_left ((source.cta false).symm.trans projected)
  have equal:=source_zero_logs_equal_of_cta_projection p thread p.slices source.log log source.trace actual.1 maps
  simpa only [equal] using annotated

#print axioms RawExecutionSnapshot.logged_source
end HopperMatmulParam
