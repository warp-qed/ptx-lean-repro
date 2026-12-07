import Kernels.HopperMatmulParam.SourceRefillByteWitnessProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem trace_counter_present
    {tripCount : BitVec 32} {log : List SourceIteration}
    (tests : SourceIterationTrace tripCount 0 log) (positive : 0<tripCount.toNat)
    (counter : BitVec 32) (before : counter.toNat<tripCount.toNat) :
    ∃ clock,(counter,clock)∈log := by
  have length:=tests.from_zero_length
  rw [max_eq_right (show 1≤tripCount.toNat by omega)] at length
  have inside : counter.toNat<log.length := by omega
  let clock:=(log[counter.toNat]'inside).2
  have word : (log[counter.toNat]'inside).1=counter :=
    BitVec.eq_of_toNat_eq (tests.from_zero_counter_at counter.toNat inside)
  have entry : log[counter.toNat]'inside=(counter,clock):=Prod.ext word rfl
  refine ⟨clock,?_⟩
  rw [←entry]
  exact List.mem_iff_getElem?.mpr ⟨counter.toNat,List.getElem?_eq_getElem inside⟩

/-- No actual source copy may have its own complete-tx credited to an
earlier generation of its stage. A hypothetical earlier completed phase
has a real producer wait before this copy's issue; actual write provenance
and the existing Coherence law reject that cycle. -/
theorem source_copy_completion_phase_lower_bound
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (log : List SourceIteration) (tests : SourceIterationTrace p.slices 0 log)
    (actual : ∀ iteration∈log,SourceMapControlIteration p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) p.slices true iteration)
    (cta : sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
      [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
        log.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2))
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices log)
    (issue completion completionIndex : Nat) (state : MBarrierCounts)
    (issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (completionPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (generationStage site.1)) completionIndex completion)
    (completionActive : (w.mbarriers.state (stageObject (generationStage site.1))
      completionIndex).active=some state) :
    site.1/2≤state.primary := by
  by_contra notLater
  have earlierPhase : state.primary<site.1/2 := by omega
  have later : 2≤site.1 := by omega
  obtain ⟨counter,clock,counterMember,enabled,tile,issueClock⟩:=
    source_copy_site_refill p (coord p 0) p.slices log site member later
  have positive : 0<p.slices.toNat := by have bound:=pre.atLeastTwoSlices;omega
  have counterBefore : counter.toNat<p.slices.toNat :=
    tests.member_counter_bound (by simpa using positive) (counter,clock) counterMember
  let earlierRaw:=2*state.primary+site.1%2
  have rawOrder : earlierRaw≤counter.toNat := by
    dsimp only [earlierRaw]
    omega
  let earlier : BitVec 32:=BitVec.ofNat 32 earlierRaw
  have earlierWord : earlier.toNat=earlierRaw := by
    change earlierRaw%4294967296=earlierRaw
    apply Nat.mod_eq_of_lt
    have range:=counter.isLt
    omega
  have earlierBefore : earlier.toNat<p.slices.toNat := by omega
  obtain ⟨earlierClock,earlierMember⟩:=trace_counter_present tests positive earlier earlierBefore
  have earlierStage : generationStage site.1=stageIndex earlier := by
    apply Fin.ext
    change site.1%2=earlier.toNat%2
    rw [earlierWord]
    dsimp only [earlierRaw]
    omega
  have refillStage : generationStage site.1=stageIndex counter := by
    apply Fin.ext
    change site.1%2=counter.toNat%2
    omega
  have control:=SourceMapControlIteration.to_source_control p initial profile (coord p 0)
    (e.execution.oracle (coord p 0)) p.slices true (earlier,earlierClock)
    (actual _ earlierMember)
  obtain ⟨waitId,waitClock,waitHere,waitRecord,waitDifference⟩:=
    SourceControlIteration.successful_wait_graph p profile initial e w admitted complete
      (coord p 0) p.slices true (earlier,earlierClock) control
  have phase:=source_inventory_wait_phase p profile initial a b pre e w constraints admitted
    complete snapshot log tests cta earlier earlierClock earlierMember waitId waitClock waitHere waitDifference
  have observedPhase : w.mbarriers.selectedPhase waitId=state.primary := by
    rw [phase,earlierWord]
    dsimp only [earlierRaw]
    omega
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩
  let record : AsyncIssueRecord:=
    ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
      .mbarrier (objectAddress p (coord p 0) (generationStage site.1)) (roleTransferBytes site.2.1)⟩
  have issueHere : (w.graph e).asyncIssue? issue=some (point,record) := by
    simp only [ExecutionGraph.asyncIssue?,issueEvent,SourceCopySite.event,sourceCopyIssueAt,point,record]
  have data:=SourceMapControlIteration.refill_matrix_data_of_candidate p profile initial a b pre
    e admitted complete w constraints (coord p 0) p.slices true (counter,clock)
    (actual _ counterMember) rfl counterBefore
  have issueForRefill : (w.graph e).asyncIssue? issue=some
      (⟨(geometry p).threadId (coord p 0),clock+7+site.2.1.val,0,0⟩,
        ⟨⟨(geometry p).threadId (coord p 0),clock+7+site.2.1.val,0⟩,
          .mbarrier (objectAddress p (coord p 0) (stageIndex counter)) (roleTransferBytes site.2.1)⟩) := by
    simpa only [point,record,issueClock,refillStage] using issueHere
  obtain ⟨effect,byte,value,address,write,access,asyncProxy,ownData⟩:=
    data.actual_write_byte p profile initial a b e w admitted complete (coord p 0)
      p.slices true (counter,clock) (by simp [enabled]) site.2.1 issue issueForRefill
  have programHere:=(w.graph e).event_of_async_issue issue point record issueHere
  have issuePoint : (w.graph e).programPoint issue=some point :=
    (w.graph e).program_point_of_event issue _ point programHere rfl
  have ordered:=source_inventory_clocks_ordered p profile initial a b pre e admitted complete log cta
  have before:=(source_inventory_wait_before_refill_issue p profile initial e w p.slices log
    tests ordered earlier counter earlierClock clock earlierMember counterMember (by omega)
    site.2.1 waitId waitClock issue site.2.2 waitHere waitDifference issuePoint issueClock)
  obtain ⟨object,waitIndex,waitLayout,waitPosition⟩:=constraints.mbarriers.covers waitId
    (successfulAcquireRecord p (coord p 0) earlier) waitRecord
  have expectedLayout : (w.graph e).layout (successfulAcquireRecord p (coord p 0) earlier).address=
      some (stageObject (stageIndex earlier)) :=
    barrier_object_layout p initial (coord p 0) (stageIndex earlier)
  have objectEq:=Option.some.inj (waitLayout.symm.trans expectedLayout)
  subst object
  have position:=completionPosition
  have active:=completionActive
  rw [earlierStage] at position active
  have impossible:=source_completion_phase_ne_wait_before_issue p profile initial a b pre e w
    constraints complete (coord p 0) (coord p 0) earlier issue completion completionIndex
    waitId waitIndex waitClock effect point record state byte value address
    issueHere rfl own position active waitPosition waitHere write access asyncProxy ownData before
  exact impossible observedPhase.symm

#print axioms source_copy_completion_phase_lower_bound
end HopperMatmulParam
