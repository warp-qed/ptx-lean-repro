import Kernels.HopperMatmulParam.MapControlLogProof
import Kernels.HopperMatmulParam.SourceBulkEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- One source log accounts for every actual mbarrier-owned copy issue,
every actual CTA invocation, and the descriptor invariant at each iteration.
This inventory is a derived source fact, not a new admission predicate. -/
theorem LoopTrace.source_bulk_control_log
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    entry.pc=24 → entry.status=.running → DescriptorRegisters p entry →
    ∃ log : List SourceIteration,
      SourceIterationTrace tripCount counter log ∧
      (∀ iteration∈log,SourceMapControlIteration p initial profile thread O tripCount producer iteration) ∧
      bulkIssueEvents final.events=bulkIssueEvents entry.events++
        log.flatMap (refillCopyIssueLog p thread tripCount producer) ∧
      ∀ returning,sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
  induction trace with
  | @finish index counter entry snapshot exit=>
    intro pc running maps
    refine ⟨[(counter,snapshot.ctaClock)],.finish counter snapshot.ctaClock exit,?_,?_,?_⟩
    · intro iteration member
      have equal:=List.mem_singleton.mp member
      subst iteration
      exact ⟨index,entry,snapshot,pc,running,rfl,maps⟩
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        snapshot.bulk_issue_projection a b pre maps
    · intro returning
      simpa only [List.map_cons,List.map_nil,List.singleton_append,IterationSnapshot.ctaClock]
        using snapshot.source_cta_points returning
  | @advance index counter entry snapshot again count final tail ih=>
    intro pc running maps
    have frame:=loop_backedge_frame counter tripCount snapshot.refilled snapshot.refillPC
    have nextPC : snapshot.final.pc=24 := by
      simpa only [IterationSnapshot.final,again,ite_true] using frame.1
    have nextRunning : snapshot.final.status=.running:=frame.2.1.trans snapshot.refillRunning
    obtain ⟨log,tests,actual,issues,cta⟩:=ih nextPC nextRunning
      (fun role=>(snapshot.map_register role).trans (maps role))
    refine ⟨(counter,snapshot.ctaClock)::log,.advance counter snapshot.ctaClock again tests,?_,?_,?_⟩
    · intro iteration member
      rcases List.mem_cons.mp member with equal | here
      · subst iteration
        exact ⟨index,entry,snapshot,pc,running,rfl,maps⟩
      · exact actual iteration here
    · rw [issues,snapshot.bulk_issue_projection a b pre maps]
      simp only [List.flatMap_cons,List.append_assoc]
    · intro returning
      rw [cta returning,snapshot.source_cta_points returning]
      simp only [List.map_cons,List.append_assoc,List.singleton_append,IterationSnapshot.ctaClock]

/-- Exhaustive actual-source inventory for any complete run under the
original Pre: four producer prefill issues followed by exactly the actual
enabled two-copy refills. The same log retains CTA positions and snapshots. -/
theorem RawExecutionSnapshot.source_bulk_control_log
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (∀ iteration∈log,SourceMapControlIteration p initial profile thread O
        snapshot.entry.tripCount (producerFlag p thread) iteration) ∧
      bulkIssueEvents snapshot.output.final.events=prefillCopyIssueLog p thread++
        log.flatMap (refillCopyIssueLog p thread snapshot.entry.tripCount (producerFlag p thread)) ∧
      ∀ returning,sourceCtaPoints returning snapshot.output.final.events=
        sourceCtaPoints returning snapshot.entry.ready.events++
          log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
  have maps:=snapshot.entry.ready_descriptor_registers p profile initial a b pre thread O
  obtain ⟨log,tests,actual,issues,cta⟩:=snapshot.loopTrace.source_bulk_control_log
    a b pre snapshot.entry.readyPC snapshot.entry.readyRunning maps
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  refine ⟨log,tests,actual,?_,?_⟩
  · change bulkIssueEvents (exitState p thread snapshot.output.written).events=_
    rw [exit_bulk_issue_projection,snapshot.output.trace.bulk_issue_projection,address,issues,
      snapshot.entry.bulk_issue_projection a b pre]
  · intro returning
    change sourceCtaPoints returning (exitState p thread snapshot.output.written).events=_
    rw [source_cta_points_exit,snapshot.output.trace.source_cta_points returning,address,cta returning]

#print axioms LoopTrace.source_bulk_control_log
#print axioms RawExecutionSnapshot.source_bulk_control_log
end HopperMatmulParam
