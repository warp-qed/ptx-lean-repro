import Kernels.HopperMatmulParam.SourceCopyWriteOrderProof
import Kernels.HopperMatmulParam.SourceCausalProofFacts
import Kernels.HopperMatmulParam.SourceRefillAccessByteProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

instance {launch : KernelLaunch} {e : ObservedExecution launch} {w : ConsistencyWitness} :
    Coe (SourceCausalProofFacts e w) (CausalityOrderingEvidence e w) where
  coe := fun facts => facts.toCausalityProtocolEvidence.orderingEvidence

private theorem source_arrival_emitter_producer (p : Params)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) (record : MBarrierRecord)
    (shape : ProgramBarrierShape p thread point record)
    (operation : record.operation=.update (.arrive 1 false 2304 false) none) :
    producerFlag p thread=true := by
  cases shape with
  | «initialize» stage yes identity=>cases operation
  | arrive stage yes identity=>exact yes
  | wait counter success=>cases operation

private theorem inventory_counter_present
    {tripCount : BitVec 32} {log : List SourceIteration}
    (tests : SourceIterationTrace tripCount 0 log) (positive : 0 < tripCount.toNat)
    (counter : BitVec 32) (before : counter.toNat < tripCount.toNat) :
    ∃ clock,(counter,clock)∈log := by
  have length:=tests.from_zero_length
  rw [max_eq_right (show 1 ≤ tripCount.toNat by omega)] at length
  have inside : counter.toNat < log.length := by omega
  let clock:=(log[counter.toNat]'inside).2
  have word : (log[counter.toNat]'inside).1=counter :=
    BitVec.eq_of_toNat_eq (tests.from_zero_counter_at counter.toNat inside)
  have entry : log[counter.toNat]'inside=(counter,clock):=Prod.ext word rfl
  refine ⟨clock,?_⟩
  rw [←entry]
  exact List.mem_iff_getElem?.mpr ⟨counter.toNat,List.getElem?_eq_getElem inside⟩

private theorem trace_counter_present
    {tripCount : BitVec 32} {log : List SourceIteration}
    (tests : SourceIterationTrace tripCount 0 log) (positive : 0 < tripCount.toNat)
    (counter : BitVec 32) (before : counter.toNat < tripCount.toNat) :
    ∃ clock,(counter,clock)∈log :=
  inventory_counter_present tests positive counter before

theorem graph_arrival_before_successful_wait_matching_phase_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (arrivalIndex waitIndex arrival waitId : Nat)
    (record : MBarrierRecord) (wait : MBarrierWaitRecord) (arrivalState : MBarrierCounts)
    (arrivalPosition : ExecutionGraph.mbarrierPosition w.mbarriers object arrivalIndex arrival)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers object waitIndex waitId)
    (waitHere : (w.graph e).mbarrier? waitId=some record)
    (operation : record.operation=.wait wait) (primary : wait.phaseKind=.primary) (success : wait.success=true)
    (arrivalActive : (w.mbarriers.state object arrivalIndex).active=some arrivalState)
    (samePhase : arrivalState.primary=w.mbarriers.selectedPhase waitId) :
    arrivalIndex<waitIndex := by
  by_contra notBefore
  have ordered : waitIndex ≤ arrivalIndex:=by omega
  have bound : arrivalIndex ≤ (w.mbarriers.history object).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp arrivalPosition).1
  have transition:=constraints.mbarriers.transition object waitIndex waitId record waitPosition waitHere
  rw [operation] at transition
  obtain ⟨waitState,waitActive,checked,next⟩:=MBarrierLife.apply_wait_state _ _ _ wait transition
  have phase:=MBarrierLife.successful_primary_wait_precedes_current
    _ waitState (w.mbarriers.selectedPhase waitId) wait primary success checked
  obtain ⟨after,activeAfter,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial matrixA matrixB pre e w complete)
    object waitIndex arrivalIndex ordered bound waitState waitActive
  have same:=Option.some.inj (activeAfter.symm.trans arrivalActive)
  subst after
  omega

theorem graph_mbarrier_history_epoch_zero_of_causal_facts (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (constraints : SourceCausalProofFacts e w)
    (complete : e.execution.Complete) (object : PhysicalByte) (index : Nat)
    (bound : index≤(w.mbarriers.history object).length) :
    (w.mbarriers.state object index).epoch=0 := by
  revert bound
  induction index with
  | zero=>
    intro bound
    rw [constraints.mbarriers.initial object]
    rfl
  | succ index ih=>
    intro bound
    have inside : index<(w.mbarriers.history object).length := by omega
    let id := (w.mbarriers.history object)[index]'inside
    have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
      List.getElem?_eq_getElem inside
    obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have transition:=constraints.mbarriers.transition object index id record position found
    have unchanged:=MBarrierLife.apply_epoch_of_no_invalidation
      (w.mbarriers.state object index) (w.mbarriers.state object (index+1))
      (w.mbarriers.selectedPhase id) record.operation
      (graph_mbarrier_no_invalidation p profile initial matrixA matrixB pre e w complete id record found) transition
    exact unchanged.trans (ih (by omega))


theorem source_bulk_complete_tx_successful_wait_strong_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (issuer thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (issue complete waitId waitClock : Nat) (point : ProgramPoint) (issueRecord : AsyncIssueRecord)
    (issueHere : (w.graph e).asyncIssue? issue=some (point,issueRecord))
    (emitter : point.thread=(geometry p).threadId issuer)
    (own : (w.graph e).bulkCompleteTxOf issue complete)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock)) :
    (w.graph e).strong complete waitId := by
  obtain ⟨actualPoint,actualRecord,address,bytes,control,actualHere,completion,effect,
    controlHere,controlAddress,controlOperation,release,scope⟩:=own
  obtain ⟨effectPoint,effectRecord,event,effectHere,eventHere,identity⟩:=effect
  have pairEq:=(Option.some.inj (effectHere.symm.trans issueHere))
  have recordEq : effectRecord=issueRecord:=congrArg Prod.snd pairEq
  have effectIdentity : event.origin.asyncIdentity?=some issueRecord.identity := by
    rw [←recordEq];exact identity
  have owner:=constraints.asyncIdentities.issueOwner issue point issueRecord issueHere
  have participant : event.origin.participant=.gpuThread ((geometry p).threadId issuer) := by
    cases origin : event.origin with
    | asynchronous actualIssuer instruction agent slot=>
      have equal : (⟨actualIssuer,instruction,agent⟩ : AsyncIdentity)=issueRecord.identity := by
        simpa only [origin,EventOrigin.asyncIdentity?,Option.some.injEq] using effectIdentity
      have issuerEq:=congrArg AsyncIdentity.issuer equal
      simp only [origin,EventOrigin.participant]
      exact congrArg Participant.gpuThread (issuerEq.trans (owner.1.trans emitter))
    | program actual=>simp [origin,EventOrigin.asyncIdentity?] at effectIdentity
    | observer launch address=>simp [origin,EventOrigin.asyncIdentity?] at effectIdentity
    | boundary launch=>simp [origin,EventOrigin.asyncIdentity?] at effectIdentity
  have kind : event.kind=.mbarrier control := by
    unfold ExecutionGraph.mbarrier? at controlHere
    rw [eventHere] at controlHere
    cases actualKind : event.kind <;> simp_all
  refine ⟨event,successfulAcquireEvent p thread counter waitClock,eventHere,waitHere,?_⟩
  simp only [Event.morallyStrong,Event.memory?,kind,successfulAcquireEvent]
  refine ⟨Or.inr (Or.inr ⟨.cluster,.cta,?_,rfl,?_,?_⟩),?_⟩
  · simp [Event.scope?,kind,scope]
  · rw [participant]
    change ((geometry p).threadId issuer).cta.cluster=((geometry p).threadId thread).cta.cluster
    rw [thread_cta,thread_cta]
  · rw [participant]
    change ((geometry p).threadId thread).cta=((geometry p).threadId issuer).cta
    rw [thread_cta,thread_cta]
  · simp [Event.proxy,kind]


theorem source_completion_observed_by_matching_wait_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (issuer thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (issue completion completionIndex waitId waitIndex waitClock : Nat)
    (point : ProgramPoint) (issueRecord : AsyncIssueRecord) (state : MBarrierCounts)
    (issueHere : (w.graph e).asyncIssue? issue=some (point,issueRecord))
    (emitter : point.thread=(geometry p).threadId issuer)
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (completionPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) completionIndex completion)
    (completionActive : (w.mbarriers.state (stageObject (stageIndex counter)) completionIndex).active=some state)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) waitIndex waitId)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock))
    (phase : state.primary=w.mbarriers.selectedPhase waitId) :
    (w.graph e).observesBulkCompletion w.mbarriers issue waitId ∧
    (w.graph e).bulkReleaseCompletionInScope issue waitId := by
  have ownership:=own
  obtain ⟨actualPoint,actualRecord,address,bytes,control,actualHere,completionKind,
    effect,controlHere,controlAddress,controlOperation,release,scope⟩:=ownership
  have waitRecord : (w.graph e).mbarrier? waitId=some (successfulAcquireRecord p thread counter) := by
    simp [ExecutionGraph.mbarrier?,waitHere,successfulAcquireEvent]
  have before:=graph_arrival_before_successful_wait_matching_phase_of_causal_facts
    p profile initial matrixA matrixB pre e w constraints complete
    (stageObject (stageIndex counter)) completionIndex waitIndex completion waitId
    (successfulAcquireRecord p thread counter)
    ⟨.primary,.parity (phaseWord counter),true,none⟩ state
    completionPosition waitPosition waitRecord rfl rfl rfl completionActive phase
  have completionEpoch:=graph_mbarrier_history_epoch_zero_of_causal_facts
    p profile initial matrixA matrixB pre e w constraints complete
    (stageObject (stageIndex counter)) completionIndex
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp completionPosition).1)
  have waitEpoch:=graph_mbarrier_history_epoch_zero_of_causal_facts
    p profile initial matrixA matrixB pre e w constraints complete
    (stageObject (stageIndex counter)) waitIndex
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp waitPosition).1)
  refine ⟨⟨completion,stageObject (stageIndex counter),completionIndex,waitIndex,
    control,successfulAcquireRecord p thread counter,
    ⟨.primary,.parity (phaseWord counter),true,none⟩,state,own,
    completionPosition,waitPosition,before,controlHere,waitRecord,rfl,rfl,
    completionActive,completionEpoch.trans waitEpoch.symm,
    Or.inl ⟨rfl,phase.symm⟩⟩,?_⟩
  exact ⟨completion,own,source_bulk_complete_tx_successful_wait_strong_of_causal_facts
    p profile initial e w constraints issuer thread counter issue completion waitId waitClock
    point issueRecord issueHere emitter own waitHere⟩

theorem graph_annotated_wait_before_refill_arrival_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p))
    (tripA tripB : BitVec 32) (logA logB : List SourceIteration)
    (testsA : SourceIterationTrace tripA 0 logA) (testsB : SourceIterationTrace tripB 0 logB)
    (ctaA : sourceCtaPoints false (e.execution.finalState first).events=
      [sourceCtaPoint p first (firstBarrierSteps p first+1)]++
        logA.map (fun iteration=>sourceCtaPoint p first iteration.2))
    (ctaB : sourceCtaPoints false (e.execution.finalState second).events=
      [sourceCtaPoint p second (firstBarrierSteps p second+1)]++
        logB.map (fun iteration=>sourceCtaPoint p second iteration.2))
    (arrivalsB : sourceArrivals (e.execution.finalState second).events=
      (if producerFlag p second then [sourceArrivalAt p second 0 13,sourceArrivalAt p second 1 16] else [])++
        logB.flatMap (fun iteration=>refillArrivalLog p second tripB (producerFlag p second)
          (iteration.1,iteration.2+6)))
    (counter : BitVec 32) (clockA clockB : Nat)
    (memberA : (counter,clockA)∈logA) (memberB : (counter,clockB)∈logB)
    (actualA : SourceControlIteration p initial profile first (e.execution.oracle first)
      tripA (producerFlag p first) (counter,clockA))
    (activeB : (refillFlag counter tripB && producerFlag p second)=true) :
    ∃ waitId waitClock refill,
      (w.graph e).event? waitId=some (successfulAcquireEvent p first counter waitClock) ∧
      waitClock+10=clockA ∧
      (w.graph e).event? refill=some
        ⟨.program (sourceArrivalAt p second (stageIndex counter) (clockB+6)).1,
          .mbarrier (sourceArrivalAt p second (stageIndex counter) (clockB+6)).2⟩ ∧
      w.base e waitId refill := by
  have atA:=annotated_cta_source_at_counter p profile initial e first tripA logA testsA ctaA
    counter clockA memberA
  have atB:=annotated_cta_source_at_counter p profile initial e second tripB logB testsB ctaB
    counter clockB memberB
  obtain ⟨ctaArrival,ctaReturn,returnPoint,arrivalHere,returnHere,normalized,barrier⟩:=
    graph_cta_same_source_ordinal_synchronizes p profile initial matrixA matrixB pre e w constraints complete admission
      first second (counter.toNat+1) _ _ _ _ atA atB
  obtain ⟨waitId,waitClock,waitHere,waitRecord,difference⟩:=
    SourceControlIteration.successful_wait_graph p profile initial e w admitted complete first
      tripA (producerFlag p first) (counter,clockA) actualA
  let refillPoint:=sourceArrivalAt p second (stageIndex counter) (clockB+6)
  have refillMember : refillPoint∈sourceArrivals (e.execution.finalState second).events := by
    rw [arrivalsB]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨(counter,clockB),memberB,?_⟩
    simp only [refillArrivalLog,activeB,ite_true,List.mem_singleton]
    rfl
  obtain ⟨refill,refillHere⟩:=source_arrival_member_has_graph_event p profile initial e w
    second refillPoint.1 refillPoint.2 refillMember
  let waitPoint : ProgramPoint:=⟨(geometry p).threadId first,waitClock,0,0⟩
  have waitPointHere:=(w.graph e).program_point_of_event waitId
    (successfulAcquireEvent p first counter waitClock) waitPoint waitHere rfl
  have ctaPointHere:=cta_arrival_program_point (w.graph e) ctaArrival
    (sourceCtaPoint p first clockA).1 (sourceCtaPoint p first clockA).2 arrivalHere
  have waitBefore : (w.graph e).po waitId ctaArrival :=
    (w.graph e).po_of_instruction_lt _ _ _ _ waitPointHere ctaPointHere rfl (by
      change waitClock<clockA
      change waitClock+10=clockA at difference
      omega)
  obtain ⟨returnEvent,returnEventHere,returnOrigin,returnKind⟩:=
    (w.graph e).return_info ctaReturn returnPoint (sourceCtaPoint p second clockB).2 returnHere
  have returnPointHere:=(w.graph e).program_point_of_event ctaReturn
    returnEvent returnPoint returnEventHere returnOrigin
  have refillPointHere:=(w.graph e).program_point_of_event refill
    ⟨.program refillPoint.1,.mbarrier refillPoint.2⟩ refillPoint.1 refillHere rfl
  have returnThread : returnPoint.thread=(geometry p).threadId second :=
    congrArg ProgramPoint.thread normalized
  have returnClock : returnPoint.instruction=clockB :=
    congrArg ProgramPoint.instruction normalized
  have returnBefore : (w.graph e).po ctaReturn refill :=
    (w.graph e).po_of_instruction_lt _ _ _ _ returnPointHere refillPointHere returnThread (by
      change returnPoint.instruction<clockB+6
      rw [returnClock]
      omega)
  have barrierBase : w.base e ctaArrival ctaReturn :=
    (w.graph e).copy_aware_base_subset_wgmma_base w.barriers w.mbarriers
      ((w.graph e).ordinary_base_subset_copy_aware_base w.barriers w.mbarriers
        ((w.graph e).sw_into_ordinary_base w.barriers (Or.inr (Or.inl barrier))))
  have waitBase : w.base e waitId ctaArrival :=
    (w.graph e).po_into_wgmma_base w.barriers w.mbarriers waitBefore
  have refillBase : w.base e ctaReturn refill :=
    (w.graph e).po_into_wgmma_base w.barriers w.mbarriers returnBefore
  exact ⟨waitId,waitClock,refill,waitHere,difference,refillHere,
    Rel.tc_trans waitBase (Rel.tc_trans barrierBase refillBase)⟩


theorem graph_barrier_history_count_invariant_of_causal_facts (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (constraints : SourceCausalProofFacts e w)
    (complete : e.execution.Complete) (object : PhysicalByte) (index : Nat)
    (bound : index≤(w.mbarriers.history object).length) :
    BarrierHistoryCountInvariant (barrierHistoryArrivals (w.graph e) w.mbarriers object index)
      (w.mbarriers.state object index) := by
  revert bound
  induction index with
  | zero=>
    intro bound
    rw [constraints.mbarriers.initial object]
    rfl
  | succ index ih=>
    intro bound
    let graph:=w.graph e
    let arrivals:=barrierHistoryArrivals graph w.mbarriers object index
    have inside : index<(w.mbarriers.history object).length := by omega
    let id:=(w.mbarriers.history object)[index]'inside
    have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
      List.getElem?_eq_getElem inside
    have lookup:=position
    change (w.mbarriers.history object)[index]?=some id at lookup
    have counted :
        barrierHistoryArrivals graph w.mbarriers object (index+1)=
          arrivals+barrierArrivalDelta graph id := by
      change arrivals+(match (w.mbarriers.history object)[index]? with
        | some entry=>barrierArrivalDelta graph entry
        | none=>0)=_
      rw [lookup]
    have before : BarrierHistoryCountInvariant arrivals (w.mbarriers.state object index) :=
      ih (by omega)
    obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have transition:=constraints.mbarriers.transition object index id record position found
    rcases graph_mbarrier_record_shape p profile initial matrixA matrixB pre e w complete id record found with
      ⟨thread,point,here,shape⟩ | completion
    · cases shape with
      | «initialize» stage producer identity=>
        have delta : barrierArrivalDelta graph id=0 := by simp [barrierArrivalDelta,graph,found]
        obtain ⟨state,active,initialized,nextActive⟩:=MBarrierLife.apply_initialize_data
          _ _ (w.mbarriers.selectedPhase id) .v0 1 transition
        have beforeZero : arrivals=0 := by
          simpa only [BarrierHistoryCountInvariant,active] using before
        have known : MBarrierCounts.initialize .v0 1=.ok ⟨.v0,0,0,1,1,0,false,0⟩ := rfl
        have stateEq:=Except.ok.inj (initialized.symm.trans known)
        rw [BarrierHistoryCountInvariant,nextActive,counted,delta,Nat.add_zero,beforeZero,stateEq]
        exact barrier_count_initial
      | arrive stage producer identity=>
        have delta : barrierArrivalDelta graph id=1 := by simp [barrierArrivalDelta,graph,found]
        obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
          _ _ (w.mbarriers.selectedPhase id) (.arrive 1 false 2304 false) none transition
        have oldCounts : BarrierCountInvariant arrivals state := by
          simpa only [BarrierHistoryCountInvariant,active] using before
        rw [BarrierHistoryCountInvariant,nextActive,counted,delta]
        exact barrier_count_after_arrive arrivals state result oldCounts updated
      | wait counter success=>
        have delta : barrierArrivalDelta graph id=0 := by simp [barrierArrivalDelta,graph,found]
        obtain ⟨state,active,checked,nextEq⟩:=MBarrierLife.apply_wait_state
          _ _ (w.mbarriers.selectedPhase id) _ transition
        rw [nextEq,counted,delta,Nat.add_zero]
        exact before
    · obtain ⟨bytes,operation,semantics,scope⟩:=completion
      have delta : barrierArrivalDelta graph id=0 := by simp [barrierArrivalDelta,graph,found,operation]
      rw [operation] at transition
      obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
        _ _ (w.mbarriers.selectedPhase id) (.completeTx bytes) none transition
      have oldCounts : BarrierCountInvariant arrivals state := by
        simpa only [BarrierHistoryCountInvariant,active] using before
      rw [BarrierHistoryCountInvariant,nextActive,counted,delta,Nat.add_zero]
      exact barrier_count_after_complete_tx arrivals bytes state result oldCounts updated


theorem graph_barrier_arrival_phase_is_history_ordinal_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).mbarrier? id=some record)
    (arrival : record.operation=.update (.arrive 1 false 2304 false) none) :
    ∃ state : MBarrierCounts,
      (w.mbarriers.state object index).active=some state ∧
      state.pending=1 ∧
      state.primary=barrierHistoryArrivals (w.graph e) w.mbarriers object index ∧
      (w.mbarriers.state object index).epoch=0 := by
  have inside : index<(w.mbarriers.history object).length :=
    (List.getElem?_eq_some_iff.mp position).1
  have transition:=constraints.mbarriers.transition object index id record position found
  rw [arrival] at transition
  obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
    _ _ (w.mbarriers.selectedPhase id) (.arrive 1 false 2304 false) none transition
  obtain ⟨middle,flag,raw,finished⟩:=MBarrierCounts.update_data state result _ updated
  have atLeastOne:=(MBarrierCounts.raw_arrive_without_drop_data
    state middle 1 2304 false flag raw).2.1
  have invariant:=graph_barrier_history_count_invariant_of_causal_facts
    p profile initial matrixA matrixB pre e w constraints complete object index (by omega)
  have counts : BarrierCountInvariant
      (barrierHistoryArrivals (w.graph e) w.mbarriers object index) state := by
    simpa only [BarrierHistoryCountInvariant,active] using invariant
  obtain ⟨layout,expected,bound,balance⟩:=counts
  have pending : state.pending=1 := by omega
  refine ⟨state,active,pending,?_,?_⟩
  · omega
  · exact graph_mbarrier_history_epoch_zero_of_causal_facts
      p profile initial matrixA matrixB pre e w constraints complete object index (by omega)

theorem graph_history_source_arrivals_mem_iff_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (arrival : ProgramPoint×MBarrierRecord) :
    arrival∈historySourceArrivals (w.graph e) w.mbarriers object ↔
      arrival∈sourceObjectArrivals (w.graph e) object
        (e.execution.finalState (coord p 0)).events := by
  constructor
  · intro member
    obtain ⟨id,inHistory,projected⟩:=List.mem_filterMap.mp member
    obtain ⟨index,position⟩:=List.mem_iff_getElem?.mp inHistory
    obtain ⟨event,here,project⟩:=history_source_arrival_some (w.graph e) id arrival projected
    obtain ⟨point,operation,barrierHere⟩:=graph_source_arrival_data
      p profile initial matrixA matrixB pre e w complete id event arrival.1 arrival.2 here project
    have eventEq:=(source_arrival_some_data event arrival.1 arrival.2 project).1
    obtain ⟨record,recordHere,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have recordEq:=Option.some.inj (recordHere.symm.trans barrierHere)
    rw [recordEq] at layout
    have observed : event∈e.events := List.mem_iff_getElem?.mpr ⟨id,here⟩
    have raw:=observed_program_event_in_execution e event arrival.1 observed (by rw [eventEq])
    obtain ⟨thread,rawMember⟩:=(e.execution.event_mem event).mp raw
    change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events at rawMember
    have shape:=(complete_thread_barrier_shape p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)) event rawMember arrival.1 arrival.2 eventEq
    have producer:=source_arrival_emitter_producer p thread arrival.1 arrival.2 shape operation
    have sameThread : thread=coord p 0 :=
      (geometry p).threadId_injective (producer_thread_id p thread producer)
    subst thread
    apply List.mem_filter.mpr
    refine ⟨List.mem_filterMap.mpr ⟨event,rawMember,project⟩,?_⟩
    exact decide_eq_true layout
  · intro member
    obtain ⟨projected,layoutBool⟩:=List.mem_filter.mp member
    have layout : (w.graph e).layout arrival.2.address=some object := of_decide_eq_true layoutBool
    obtain ⟨event,inThread,project⟩:=List.mem_filterMap.mp projected
    have eventEq:=(source_arrival_some_data event arrival.1 arrival.2 project).1
    have raw : event∈e.execution.events := (e.execution.event_mem event).mpr ⟨coord p 0,inThread⟩
    have observed : event∈e.events := by
      simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
      exact Or.inl (Or.inl (Or.inr raw))
    obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
    have graphHere : (w.graph e).event? id=some event := here
    have barrierHere : (w.graph e).mbarrier? id=some arrival.2 := by
      simp [ExecutionGraph.mbarrier?,graphHere,eventEq]
    obtain ⟨actualObject,index,actualLayout,position⟩:=constraints.mbarriers.covers id arrival.2 barrierHere
    have objects:=Option.some.inj (actualLayout.symm.trans layout)
    subst actualObject
    apply List.mem_filterMap.mpr
    refine ⟨id,List.mem_iff_getElem?.mpr ⟨index,position⟩,?_⟩
    simpa [historySourceArrival,graphHere] using project


theorem graph_barrier_arrival_history_iff_source_order_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (i j a b : Nat) (ra rb : MBarrierRecord)
    (pa : ExecutionGraph.mbarrierPosition w.mbarriers object i a)
    (pb : ExecutionGraph.mbarrierPosition w.mbarriers object j b)
    (ha : (w.graph e).mbarrier? a=some ra)
    (hb : (w.graph e).mbarrier? b=some rb)
    (oa : ra.operation=.update (.arrive 1 false 2304 false) none)
    (ob : rb.operation=.update (.arrive 1 false 2304 false) none) :
    i<j ↔ (w.graph e).po a b := by
  constructor
  · intro ordered
    obtain ⟨first,pointA⟩:=graph_mbarrier_arrival_producer_point
      p profile initial matrixA matrixB pre e w complete a ra 1 2304 false false none ha oa
    obtain ⟨second,pointB⟩:=graph_mbarrier_arrival_producer_point
      p profile initial matrixA matrixB pre e w complete b rb 1 2304 false false none hb ob
    rcases lt_trichotomy first second with before | same | after
    · exact (w.graph e).po_of_instruction_lt a b _ _ pointA pointB rfl before
    · rw [same] at pointA
      have ids:=constraints.programPoints a b _ pointA pointB
      have positions : i=j := (constraints.mbarriers.uniqueHistory object).eq_of_getElem?_eq
        (List.getElem?_eq_some_iff.mp pa).1 (by rw [pa,pb,ids])
      omega
    · have reversed:=(w.graph e).po_of_instruction_lt b a _ _ pointB pointA rfl after
      have reverseOrder:=constraints.mbarriers.programOrder object j i b a pb pa reversed
      omega
  · exact constraints.mbarriers.programOrder object i j a b pa pb

theorem graph_history_source_arrivals_ordered_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete) (object : PhysicalByte) :
    (historySourceArrivals (w.graph e) w.mbarriers object).Pairwise SourceArrivalBefore := by
  let graph:=w.graph e
  let project:=historySourceArrival graph
  have ordered : (w.mbarriers.history object).Pairwise
      (fun a b=>∀ first,project a=some first →
        ∀ second,project b=some second → SourceArrivalBefore first second) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj before first firstHere second secondHere
    let a:=(w.mbarriers.history object)[i]'hi
    let b:=(w.mbarriers.history object)[j]'hj
    have pa : ExecutionGraph.mbarrierPosition w.mbarriers object i a :=
      List.getElem?_eq_getElem hi
    have pb : ExecutionGraph.mbarrierPosition w.mbarriers object j b :=
      List.getElem?_eq_getElem hj
    obtain ⟨eventA,hereA,projectA⟩:=history_source_arrival_some graph a first firstHere
    obtain ⟨eventB,hereB,projectB⟩:=history_source_arrival_some graph b second secondHere
    obtain ⟨pointA,opA,barrierA⟩:=graph_source_arrival_data
      p profile initial matrixA matrixB pre e w complete a eventA first.1 first.2 hereA projectA
    obtain ⟨pointB,opB,barrierB⟩:=graph_source_arrival_data
      p profile initial matrixA matrixB pre e w complete b eventB second.1 second.2 hereB projectB
    have eventEqA:=(source_arrival_some_data eventA first.1 first.2 projectA).1
    have eventEqB:=(source_arrival_some_data eventB second.1 second.2 projectB).1
    have programA : graph.programPoint a=some first.1 := by
      simp [ExecutionGraph.programPoint,hereA,eventEqA,Event.programPoint,EventOrigin.programPoint]
    have programB : graph.programPoint b=some second.1 := by
      simp [ExecutionGraph.programPoint,hereB,eventEqB,Event.programPoint,EventOrigin.programPoint]
    have source:=(graph_barrier_arrival_history_iff_source_order_of_causal_facts
      p profile initial matrixA matrixB pre e w constraints complete object i j a b first.2 second.2
      pa pb barrierA barrierB opA opB).mp before
    obtain ⟨actualA,actualB,foundA,foundB,orderedPoints⟩:=source
    have equalA:=Option.some.inj (foundA.symm.trans programA)
    have equalB:=Option.some.inj (foundB.symm.trans programB)
    subst actualA
    subst actualB
    have phaseA : first.1.phase=0 := congrArg ProgramPoint.phase pointA
    have phaseB : second.1.phase=0 := congrArg ProgramPoint.phase pointB
    have orderedClocks:=orderedPoints.2
    change first.1.instruction < second.1.instruction ∨
      first.1.instruction=second.1.instruction ∧ first.1.phase < second.1.phase at orderedClocks
    change first.1.instruction < second.1.instruction
    omega
  exact ordered.filterMap project (fun a b related first firstHere second secondHere=>
    related first firstHere second secondHere)


theorem graph_history_source_arrivals_equal_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (object : PhysicalByte) :
    historySourceArrivals (w.graph e) w.mbarriers object=
      sourceObjectArrivals (w.graph e) object
        (e.execution.finalState (coord p 0)).events := by
  have history:=graph_history_source_arrivals_ordered_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete object
  have source:=source_object_arrivals_ordered p profile initial matrixA matrixB pre e w complete admission object
  have perm:=(List.perm_ext_iff_of_nodup
    (source_arrivals_nodup_of_ordered _ history) (source_arrivals_nodup_of_ordered _ source)).mpr
      (graph_history_source_arrivals_mem_iff_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete object)
  apply List.Perm.eq_of_pairwise _ history source perm
  intro first second firstMem secondMem forward backward
  exact False.elim (Nat.lt_asymm forward backward)


theorem graph_arrival_primary_source_rank_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (object : PhysicalByte) (index id : Nat)
    (point : ProgramPoint) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩)
    (operation : record.operation=.update (.arrive 1 false 2304 false) none) :
    ∃ state : MBarrierCounts,(w.mbarriers.state object index).active=some state ∧
      (sourceObjectArrivals (w.graph e) object
        (e.execution.finalState (coord p 0)).events)[state.primary]?=some (point,record) := by
  have barrierHere : (w.graph e).mbarrier? id=some record := by simp [ExecutionGraph.mbarrier?,found]
  obtain ⟨state,active,pending,rank,epoch⟩:=
    graph_barrier_arrival_phase_is_history_ordinal_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete
      object index id record position barrierHere operation
  have project : historySourceArrival (w.graph e) id=some (point,record) := by
    simp [historySourceArrival,found,sourceArrival?,operation]
  have here:=graph_history_arrival_at_rank p profile initial matrixA matrixB pre e w complete object index id
    (point,record) position project
  rw [graph_history_source_arrivals_equal_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete admission object] at here
  exact ⟨state,active,by simpa only [rank] using here⟩


theorem graph_source_rank_determines_arrival_phase_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (object : PhysicalByte) (index id ordinal : Nat)
    (point : ProgramPoint) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩)
    (operation : record.operation=.update (.arrive 1 false 2304 false) none)
    (sourceRank : (sourceObjectArrivals (w.graph e) object
      (e.execution.finalState (coord p 0)).events)[ordinal]?=some (point,record)) :
    ∃ state : MBarrierCounts,(w.mbarriers.state object index).active=some state ∧
      state.primary=ordinal := by
  obtain ⟨state,active,rank⟩:=graph_arrival_primary_source_rank_of_causal_facts
    p profile initial matrixA matrixB pre e w constraints complete admission object index id point record position found operation
  have ordered:=source_object_arrivals_ordered p profile initial matrixA matrixB pre e w complete admission object
  have nodup:=source_arrivals_nodup_of_ordered _ ordered
  have equal:=nodup.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp rank).1
    (rank.trans sourceRank.symm)
  exact ⟨state,active,equal⟩


theorem graph_joint_source_refill_arrival_phase_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (tripCount : BitVec 32) (log : List SourceIteration)
    (tests : SourceIterationTrace tripCount 0 log)
    (positive : 2 ≤ tripCount.toNat) (range : tripCount.toNat ≤ 2^27)
    (arrivals : sourceArrivals (e.execution.finalState (coord p 0)).events=
      [sourceArrivalAt p (coord p 0) 0 13,sourceArrivalAt p (coord p 0) 1 16]++
        log.flatMap (fun iteration=>refillArrivalLog p (coord p 0) tripCount true
          (iteration.1,iteration.2+6)))
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈log)
    (active : refillFlag counter tripCount=true)
    (id : Nat) (object : PhysicalByte) (index : Nat)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).event? id=some
      ⟨.program (sourceArrivalAt p (coord p 0) (stageIndex counter) (clock+6)).1,
        .mbarrier (sourceArrivalAt p (coord p 0) (stageIndex counter) (clock+6)).2⟩) :
    object=stageObject (generationStage (counter.toNat+2)) ∧
      ∃ state : MBarrierCounts,(w.mbarriers.state object index).active=some state ∧
        state.primary=(counter.toNat+2)/2 := by
  let shifted:=log.map (fun iteration : SourceIteration=>(iteration.1,iteration.2+6))
  let arrival:=sourceArrivalAt p (coord p 0) (stageIndex counter) (clock+6)
  have shiftedTests : SourceIterationTrace tripCount 0 shifted:=tests.shift_instructions 6
  have shiftedMember : (counter,clock+6)∈shifted :=
    List.mem_map.mpr ⟨(counter,clock),member,rfl⟩
  have annotated : (counter.toNat+2,arrival)∈generationArrivalLog p (coord p 0) tripCount shifted := by
    apply List.mem_append_right
    apply List.mem_filterMap.mpr
    refine ⟨(counter,clock+6),shiftedMember,?_⟩
    simp only [active,ite_true]
    rfl
  have generations:=generation_arrival_log_exact p (coord p 0) tripCount shifted shiftedTests positive range
  have erasure : (generationArrivalLog p (coord p 0) tripCount shifted).map Prod.snd=
      sourceArrivals (e.execution.finalState (coord p 0)).events := by
    rw [generation_arrival_log_erasure,arrivals]
    simp only [shifted,List.flatMap_map]
  have tileBound : counter.toNat+2<tripCount.toNat := by
    have inRange : counter.toNat+2∈List.range' 0 tripCount.toNat := by
      rw [←generations]
      exact List.mem_map.mpr ⟨(counter.toNat+2,arrival),annotated,rfl⟩
    simpa using (List.mem_range'_1.mp inRange).2
  have layout : (w.graph e).layout arrival.2.address=
      some (stageObject (generationStage (counter.toNat+2))) :=
    (generation_arrival_layout_stage p profile initial e w (coord p 0) tripCount shifted
      (counter.toNat+2,arrival) annotated (generationStage (counter.toNat+2))).mpr rfl
  have operation:=generation_arrival_record_operation p (coord p 0) tripCount shifted
    (counter.toNat+2,arrival) annotated
  have recordHere : (w.graph e).mbarrier? id=some arrival.2 := by
    simp [ExecutionGraph.mbarrier?,found,arrival]
  obtain ⟨actualRecord,actualHere,actualLayout,qualifiers⟩:=constraints.mbarriers.entries object index id position
  have recordEq:=Option.some.inj (actualHere.symm.trans recordHere)
  rw [recordEq] at actualLayout
  have objectEq:=Option.some.inj (actualLayout.symm.trans layout)
  refine ⟨objectEq,?_⟩
  apply graph_source_rank_determines_arrival_phase_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete admission
    object index id ((counter.toNat+2)/2) arrival.1 arrival.2 position found operation
  rw [objectEq,generation_stage_filter_erasure p profile initial e w (coord p 0)
    tripCount shifted _ erasure (generationStage (counter.toNat+2))]
  exact annotated_generation_stage_rank _ tripCount.toNat (counter.toNat+2) arrival
    (generationStage (counter.toNat+2)) generations annotated tileBound rfl


theorem graph_successful_wait_before_active_phase_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (waitIndex laterIndex waitId laterId : Nat)
    (record : MBarrierRecord) (wait : MBarrierWaitRecord) (laterState : MBarrierCounts)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers object waitIndex waitId)
    (laterPosition : ExecutionGraph.mbarrierPosition w.mbarriers object laterIndex laterId)
    (waitHere : (w.graph e).mbarrier? waitId=some record)
    (operation : record.operation=.wait wait) (primary : wait.phaseKind=.primary)
    (success : wait.success=true)
    (laterActive : (w.mbarriers.state object laterIndex).active=some laterState)
    (before : w.base e waitId laterId) :
    w.mbarriers.selectedPhase waitId+1 ≤ laterState.primary := by
  have ordered:=constraints.mbarrierSerialization object waitIndex laterIndex waitId laterId
    waitPosition laterPosition before
  have bound : laterIndex ≤ (w.mbarriers.history object).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp laterPosition).1
  have transition:=constraints.mbarriers.transition object waitIndex waitId record waitPosition waitHere
  rw [operation] at transition
  obtain ⟨state,active,checked,next⟩:=MBarrierLife.apply_wait_state _ _ _ wait transition
  have phase:=MBarrierLife.successful_primary_wait_precedes_current
    _ state (w.mbarriers.selectedPhase waitId) wait primary success checked
  obtain ⟨after,activeAfter,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial matrixA matrixB pre e w complete)
    object waitIndex laterIndex (by omega) bound state active
  have same:=Option.some.inj (activeAfter.symm.trans laterActive)
  subst after
  omega


theorem graph_annotated_refilled_wait_phase_upper_bound_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (first : ThreadCoord (geometry p))
    (tripA tripB : BitVec 32) (logA logB : List SourceIteration)
    (testsA : SourceIterationTrace tripA 0 logA) (testsB : SourceIterationTrace tripB 0 logB)
    (ctaA : sourceCtaPoints false (e.execution.finalState first).events=
      [sourceCtaPoint p first (firstBarrierSteps p first+1)]++
        logA.map (fun iteration=>sourceCtaPoint p first iteration.2))
    (ctaB : sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
      [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
        logB.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2))
    (arrivalsB : sourceArrivals (e.execution.finalState (coord p 0)).events=
      (if producerFlag p (coord p 0) then [sourceArrivalAt p (coord p 0) 0 13,sourceArrivalAt p (coord p 0) 1 16] else [])++
        logB.flatMap (fun iteration=>refillArrivalLog p (coord p 0) tripB (producerFlag p (coord p 0))
          (iteration.1,iteration.2+6)))
    (counter : BitVec 32) (clockA clockB : Nat)
    (memberA : (counter,clockA)∈logA) (memberB : (counter,clockB)∈logB)
    (actualA : SourceControlIteration p initial profile first (e.execution.oracle first)
      tripA (producerFlag p first) (counter,clockA))
    (activeB : (refillFlag counter tripB && producerFlag p (coord p 0))=true)
    (positiveB : 2 ≤ tripB.toNat) (rangeB : tripB.toNat ≤ 2^27) :
    ∃ waitId waitClock refill,
      (w.graph e).event? waitId=some (successfulAcquireEvent p first counter waitClock) ∧
      waitClock+10=clockA ∧
      (w.graph e).event? refill=some
        ⟨.program (sourceArrivalAt p (coord p 0) (stageIndex counter) (clockB+6)).1,
          .mbarrier (sourceArrivalAt p (coord p 0) (stageIndex counter) (clockB+6)).2⟩ ∧
      w.base e waitId refill ∧ w.mbarriers.selectedPhase waitId ≤ counter.toNat/2 := by
  obtain ⟨waitId,waitClock,refill,waitHere,difference,refillHere,before⟩:=
    graph_annotated_wait_before_refill_arrival_of_causal_facts p profile initial matrixA matrixB pre e w constraints admitted complete admission
      first (coord p 0) tripA tripB logA logB testsA testsB ctaA ctaB arrivalsB counter clockA clockB
      memberA memberB actualA activeB
  have producer : producerFlag p (coord p 0)=true := by
    apply (producer_iff_thread_zero p (coord p 0)).mpr
    rfl
  have active : refillFlag counter tripB=true := by
    simpa only [producer,Bool.and_true] using activeB
  have sourceArrivalsB : sourceArrivals (e.execution.finalState (coord p 0)).events=
      [sourceArrivalAt p (coord p 0) 0 13,sourceArrivalAt p (coord p 0) 1 16]++
        logB.flatMap (fun iteration=>refillArrivalLog p (coord p 0) tripB true
          (iteration.1,iteration.2+6)) := by
    simpa only [producer,ite_true] using arrivalsB
  have waitRecord : (w.graph e).mbarrier? waitId=some (successfulAcquireRecord p first counter) := by
    simp [ExecutionGraph.mbarrier?,waitHere,successfulAcquireEvent]
  let refillArrival:=sourceArrivalAt p (coord p 0) (stageIndex counter) (clockB+6)
  have refillRecord : (w.graph e).mbarrier? refill=some refillArrival.2 := by
    simp [ExecutionGraph.mbarrier?,refillHere,refillArrival]
  obtain ⟨waitObject,waitIndex,waitLayout,waitPosition⟩:=
    constraints.mbarriers.covers waitId (successfulAcquireRecord p first counter) waitRecord
  obtain ⟨refillObject,refillIndex,refillLayout,refillPosition⟩:=
    constraints.mbarriers.covers refill refillArrival.2 refillRecord
  change (memory p initial).layout (objectAddress p first (stageIndex counter))=some waitObject at waitLayout
  change (memory p initial).layout (objectAddress p (coord p 0) (stageIndex counter))=some refillObject at refillLayout
  rw [barrier_object_layout] at waitLayout refillLayout
  have objects : waitObject=refillObject:=(Option.some.inj waitLayout).symm.trans (Option.some.inj refillLayout)
  rw [objects] at waitPosition
  obtain ⟨objectStage,state,activeState,phase⟩:=graph_joint_source_refill_arrival_phase_of_causal_facts
    p profile initial matrixA matrixB pre e w constraints complete admission tripB logB testsB positiveB rangeB sourceArrivalsB
      counter clockB memberB active refill refillObject refillIndex refillPosition refillHere
  have upper:=graph_successful_wait_before_active_phase_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete
    refillObject waitIndex refillIndex waitId refill (successfulAcquireRecord p first counter)
      ⟨.primary,.parity (phaseWord counter),true,none⟩ state waitPosition refillPosition waitRecord
      rfl rfl rfl activeState before
  refine ⟨waitId,waitClock,refill,waitHere,difference,refillHere,before,?_⟩
  rw [phase] at upper
  omega


theorem graph_successful_primary_wait_parity_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord) (parity : BitVec 32)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).mbarrier? id=some record)
    (operation : record.operation=.wait ⟨.primary,.parity parity,true,none⟩) :
    parity.toNat%2=w.mbarriers.selectedPhase id%2 := by
  have transition:=constraints.mbarriers.transition object index id record position found
  rw [operation] at transition
  obtain ⟨state,active,checked,next⟩:=MBarrierLife.apply_wait_state _ _ _
    ⟨.primary,.parity parity,true,none⟩ transition
  have valid:=(MBarrierLife.primary_wait_check_result _ state (w.mbarriers.selectedPhase id)
    ⟨.primary,.parity parity,true,none⟩ rfl checked).1
  simpa only [MBarrierWaitRecord.targetParityValid,beq_iff_eq] using valid

theorem graph_successful_primary_waits_ordered_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (first last a b : Nat) (ra rb : MBarrierRecord)
    (wa wb : MBarrierWaitRecord)
    (positionA : ExecutionGraph.mbarrierPosition w.mbarriers object first a)
    (positionB : ExecutionGraph.mbarrierPosition w.mbarriers object last b)
    (foundA : (w.graph e).mbarrier? a=some ra) (foundB : (w.graph e).mbarrier? b=some rb)
    (operationA : ra.operation=.wait wa) (operationB : rb.operation=.wait wb)
    (primaryA : wa.phaseKind=.primary) (primaryB : wb.phaseKind=.primary)
    (successA : wa.success=true) (successB : wb.success=true)
    (sourceBefore : (w.graph e).po a b) :
    w.mbarriers.selectedPhase a ≤ w.mbarriers.selectedPhase b := by
  have ordered:=constraints.mbarriers.programOrder object first last a b positionA positionB sourceBefore
  have bound : last ≤ (w.mbarriers.history object).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp positionB).1
  have transitionA:=constraints.mbarriers.transition object first a ra positionA foundA
  have transitionB:=constraints.mbarriers.transition object last b rb positionB foundB
  rw [operationA] at transitionA
  rw [operationB] at transitionB
  obtain ⟨stateA,activeA,checkedA,nextA⟩:=MBarrierLife.apply_wait_state _ _ _ wa transitionA
  obtain ⟨stateB,activeB,checkedB,nextB⟩:=MBarrierLife.apply_wait_state _ _ _ wb transitionB
  have selectedA:=MBarrierLife.successful_primary_wait_precedes_current
    _ stateA (w.mbarriers.selectedPhase a) wa primaryA successA checkedA
  have selectedB:=MBarrierLife.successful_primary_wait_precedes_current
    _ stateB (w.mbarriers.selectedPhase b) wb primaryB successB checkedB
  obtain ⟨after,activeAfter,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial matrixA matrixB pre e w complete)
    object first last (by omega) bound stateA activeA
  have same:=Option.some.inj (activeAfter.symm.trans activeB)
  subst after
  omega


theorem graph_source_ordered_successful_parity_waits_advance_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (first last a b : Nat) (ra rb : MBarrierRecord)
    (parityA parityB : BitVec 32)
    (positionA : ExecutionGraph.mbarrierPosition w.mbarriers object first a)
    (positionB : ExecutionGraph.mbarrierPosition w.mbarriers object last b)
    (foundA : (w.graph e).mbarrier? a=some ra) (foundB : (w.graph e).mbarrier? b=some rb)
    (operationA : ra.operation=.wait ⟨.primary,.parity parityA,true,none⟩)
    (operationB : rb.operation=.wait ⟨.primary,.parity parityB,true,none⟩)
    (different : parityA.toNat%2≠parityB.toNat%2)
    (sourceBefore : (w.graph e).po a b) :
    w.mbarriers.selectedPhase a+1 ≤ w.mbarriers.selectedPhase b := by
  have ordered:=graph_successful_primary_waits_ordered_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete
    object first last a b ra rb ⟨.primary,.parity parityA,true,none⟩
    ⟨.primary,.parity parityB,true,none⟩ positionA positionB foundA foundB operationA operationB
    rfl rfl rfl rfl sourceBefore
  have parityFirst:=graph_successful_primary_wait_parity_of_causal_facts p profile initial e w constraints
    object first a ra parityA positionA foundA operationA
  have parityLast:=graph_successful_primary_wait_parity_of_causal_facts p profile initial e w constraints
    object last b rb parityB positionB foundB operationB
  have notSame : w.mbarriers.selectedPhase a≠w.mbarriers.selectedPhase b := by
    intro same
    exact different (parityFirst.trans ((congrArg (fun value=>value%2) same).trans parityLast.symm))
  omega


theorem graph_joint_source_wait_phase_lower_bound_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (log : List SourceIteration)
    (tests : SourceIterationTrace tripCount 0 log)
    (actual : ∀ iteration∈log,SourceControlIteration p initial profile thread (e.execution.oracle thread)
      tripCount (producerFlag p thread) iteration)
    (events : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2)) :
    ∀ ordinal (bound : ordinal<log.length) waitId instruction,
      (w.graph e).event? waitId=some
        (successfulAcquireEvent p thread (log[ordinal]'bound).1 instruction) →
      instruction+10=(log[ordinal]'bound).2 →
      ordinal/2 ≤ w.mbarriers.selectedPhase waitId := by
  intro ordinal
  induction ordinal using Nat.strong_induction_on with
  | h ordinal ih=>
    intro bound waitId instruction waitHere clock
    by_cases base : ordinal<2
    · have zero : ordinal/2=0:=by omega
      omega
    · let previous:=ordinal-2
      have previousLess : previous<ordinal:=by dsimp [previous];omega
      have previousBound : previous<log.length:=by omega
      let before:=log[previous]'previousBound
      let current:=log[ordinal]'bound
      have beforeMember : before∈log:=List.getElem_mem previousBound
      obtain ⟨previousWait,previousClock,previousHere,previousRecord,previousDifference⟩:=
        SourceControlIteration.successful_wait_graph p profile initial e w admitted complete
          thread tripCount (producerFlag p thread) before (actual before beforeMember)
      have lower:=ih previous previousLess previousBound previousWait previousClock previousHere previousDifference
      have previousCounter:=tests.from_zero_counter_at previous previousBound
      have currentCounter:=tests.from_zero_counter_at ordinal bound
      change before.1.toNat=previous at previousCounter
      change current.1.toNat=ordinal at currentCounter
      have ordered:=complete_thread_source_cta_points_ordered p profile initial matrixA matrixB pre thread
        (e.execution.oracle thread) (e.execution.steps thread) (complete thread) admission false
      change (sourceCtaPoints false (e.execution.finalState thread).events).Pairwise _ at ordered
      rw [events,List.singleton_append] at ordered
      have tailOrder:=ordered.tail
      have sourceBefore:=(List.pairwise_iff_getElem.mp tailOrder) previous ordinal
        (by simpa using previousBound) (by simpa using bound) previousLess
      have clocks : before.2<current.2 := by
        simpa only [List.tail_cons,List.getElem_map,sourceCtaPoint] using sourceBefore
      let currentPoint : ProgramPoint:=⟨(geometry p).threadId thread,instruction,0,0⟩
      let previousPoint : ProgramPoint:=⟨(geometry p).threadId thread,previousClock,0,0⟩
      have pointHere:=(w.graph e).program_point_of_event waitId
        (successfulAcquireEvent p thread current.1 instruction) currentPoint waitHere rfl
      have beforeHere:=(w.graph e).program_point_of_event previousWait
        (successfulAcquireEvent p thread before.1 previousClock) previousPoint previousHere rfl
      have po : (w.graph e).po previousWait waitId :=
        (w.graph e).po_of_instruction_lt _ _ _ _ beforeHere pointHere rfl (by
          change previousClock < instruction
          change previousClock+10=before.2 at previousDifference
          change instruction+10=current.2 at clock
          have orderedClocks:=clocks
          omega)
      have currentRecord : (w.graph e).mbarrier? waitId=some (successfulAcquireRecord p thread current.1) := by
        simp [ExecutionGraph.mbarrier?,waitHere,successfulAcquireEvent,current]
      obtain ⟨object,waitIndex,layout,position⟩:=
        constraints.mbarriers.covers waitId (successfulAcquireRecord p thread current.1) currentRecord
      obtain ⟨previousObject,previousIndex,previousLayout,previousPosition⟩:=
        constraints.mbarriers.covers previousWait (successfulAcquireRecord p thread before.1) previousRecord
      have stages : stageIndex before.1=stageIndex current.1 := by
        apply Fin.ext
        change before.1.toNat%2=current.1.toNat%2
        rw [previousCounter,currentCounter]
        dsimp [previous]
        omega
      change (w.graph e).layout (objectAddress p thread (stageIndex current.1))=some object at layout
      change (w.graph e).layout (objectAddress p thread (stageIndex before.1))=some previousObject at previousLayout
      rw [stages] at previousLayout
      have objects : previousObject=object:=Option.some.inj (previousLayout.symm.trans layout)
      rw [objects] at previousPosition
      have different : (phaseWord before.1).toNat%2≠(phaseWord current.1).toNat%2 := by
        rw [phase_word_nat,phase_word_nat,previousCounter,currentCounter]
        dsimp [previous]
        omega
      have advance:=graph_source_ordered_successful_parity_waits_advance_of_causal_facts p profile initial matrixA matrixB pre e w
        constraints complete object previousIndex waitIndex previousWait waitId
        (successfulAcquireRecord p thread before.1) (successfulAcquireRecord p thread current.1)
        (phaseWord before.1) (phaseWord current.1) previousPosition position previousRecord currentRecord
        rfl rfl different po
      dsimp [previous] at lower
      omega


theorem graph_annotated_source_wait_phase_lower_bound_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (log : List SourceIteration)
    (tests : SourceIterationTrace tripCount 0 log)
    (actual : ∀ iteration∈log,SourceControlIteration p initial profile thread (e.execution.oracle thread)
      tripCount (producerFlag p thread) iteration)
    (events : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2))
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈log)
    (waitId instruction : Nat)
    (found : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter instruction))
    (difference : instruction+10=clock) :
    counter.toNat/2 ≤ w.mbarriers.selectedPhase waitId := by
  obtain ⟨ordinal,here⟩:=List.mem_iff_getElem?.mp member
  have bound:=(List.getElem?_eq_some_iff.mp here).1
  have item:=(List.getElem?_eq_some_iff.mp here).2
  have counterIndex:=tests.from_zero_counter_at ordinal bound
  rw [item] at counterIndex
  have lower:=graph_joint_source_wait_phase_lower_bound_of_causal_facts p profile initial matrixA matrixB pre e w constraints admitted complete
    admission thread tripCount log tests actual events ordinal bound waitId instruction
      (by simpa only [item] using found) (by simpa only [item] using difference)
  simpa only [counterIndex] using lower


theorem graph_barrier_successful_wait_arrival_balance_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (wait : MBarrierWaitRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).mbarrier? id=some record)
    (operation : record.operation=.wait wait)
    (primary : wait.phaseKind=.primary) (success : wait.success=true) :
    ∃ state : MBarrierCounts,
      (w.mbarriers.state object index).active=some state ∧
      state.pending≤1 ∧
      w.mbarriers.selectedPhase id+1=state.primary ∧
      w.mbarriers.selectedPhase id+2=
        barrierHistoryArrivals (w.graph e) w.mbarriers object index+state.pending ∧
      (barrierHistoryArrivals (w.graph e) w.mbarriers object index=
          w.mbarriers.selectedPhase id+1 ∨
        barrierHistoryArrivals (w.graph e) w.mbarriers object index=
          w.mbarriers.selectedPhase id+2) := by
  have inside : index<(w.mbarriers.history object).length :=
    (List.getElem?_eq_some_iff.mp position).1
  have transition:=constraints.mbarriers.transition object index id record position found
  rw [operation] at transition
  obtain ⟨state,active,checked,nextEq⟩:=MBarrierLife.apply_wait_state
    _ _ (w.mbarriers.selectedPhase id) wait transition
  have completed:=MBarrierLife.successful_primary_wait_precedes_current
    _ state (w.mbarriers.selectedPhase id) wait primary success checked
  have invariant:=graph_barrier_history_count_invariant_of_causal_facts
    p profile initial matrixA matrixB pre e w constraints complete object index (by omega)
  have counts : BarrierCountInvariant
      (barrierHistoryArrivals (w.graph e) w.mbarriers object index) state := by
    simpa only [BarrierHistoryCountInvariant,active] using invariant
  obtain ⟨layout,expected,bound,balance⟩:=counts
  refine ⟨state,active,bound,completed,?_,?_⟩ <;> omega


theorem graph_history_arrivals_le_source_total_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (object : PhysicalByte) (index : Nat)
    (bound : index ≤ (w.mbarriers.history object).length) :
    barrierHistoryArrivals (w.graph e) w.mbarriers object index ≤
      (sourceObjectArrivals (w.graph e) object (e.execution.finalState (coord p 0)).events).length := by
  have total : barrierHistoryArrivals (w.graph e) w.mbarriers object
      (w.mbarriers.history object).length=
        (sourceObjectArrivals (w.graph e) object (e.execution.finalState (coord p 0)).events).length := by
    rw [graph_history_arrivals_prefix_length p profile initial matrixA matrixB pre e w complete object
      (w.mbarriers.history object).length,List.take_length]
    change (historySourceArrivals (w.graph e) w.mbarriers object).length=_
    rw [graph_history_source_arrivals_equal_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete admission object]
  rw [←total]
  exact barrier_history_arrivals_monotone (w.graph e) w.mbarriers object bound

theorem graph_last_tiles_wait_phase_upper_bound_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (positive : 2 ≤ snapshot.entry.tripCount.toNat) (range : snapshot.entry.tripCount.toNat ≤ 2^27)
    (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (inside : counter.toNat<snapshot.entry.tripCount.toNat)
    (last : snapshot.entry.tripCount.toNat ≤ counter.toNat+2)
    (id : Nat) (object : PhysicalByte) (index : Nat)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).mbarrier? id=some (successfulAcquireRecord p thread counter)) :
    w.mbarriers.selectedPhase id ≤ counter.toNat/2 := by
  obtain ⟨record,recordHere,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
  have recordEq:=Option.some.inj (recordHere.symm.trans found)
  rw [recordEq] at layout
  change (memory p initial).layout (objectAddress p thread (stageIndex counter))=some object at layout
  rw [barrier_object_layout] at layout
  have objectEq : object=stageObject (stageIndex counter):=(Option.some.inj layout).symm
  obtain ⟨state,active,pending,completed,balance,alternatives⟩:=
    graph_barrier_successful_wait_arrival_balance_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete
      object index id (successfulAcquireRecord p thread counter)
      ⟨.primary,.parity (phaseWord counter),true,none⟩ position found rfl rfl rfl
  have historyBound:=graph_history_arrivals_le_source_total_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete
    admission object index (Nat.le_of_lt (List.getElem?_eq_some_iff.mp position).1)
  rw [objectEq,graph_producer_stage_arrival_count p profile initial matrixA matrixB pre e w complete snapshot positive range
    (stageIndex counter)] at historyBound
  change barrierHistoryArrivals (w.graph e) w.mbarriers (stageObject (stageIndex counter)) index ≤
    (snapshot.entry.tripCount.toNat+1-counter.toNat%2)/2 at historyBound
  rw [objectEq] at balance
  omega


theorem graph_complete_source_wait_phases_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (positive : 2 ≤ producerSnapshot.entry.tripCount.toNat)
    (range : producerSnapshot.entry.tripCount.toNat ≤ 2^27) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (∀ iteration∈log,SourceControlIteration p initial profile thread (e.execution.oracle thread)
        snapshot.entry.tripCount (producerFlag p thread) iteration) ∧
      sourceCtaPoints false (e.execution.finalState thread).events=
        [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
          log.map (fun iteration=>sourceCtaPoint p thread iteration.2) ∧
      ∀ counter clock,(counter,clock)∈log →
        ∃ waitId instruction,
          (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter instruction) ∧
          instruction+10=clock ∧ w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  obtain ⟨log,tests,actual,cta,wgmma,arrivals⟩:=snapshot.source_control_log matrixA matrixB pre (complete thread)
  obtain ⟨producerLog,producerTests,producerActual,producerCta,producerWgmma,producerArrivals⟩:=
    producerSnapshot.source_control_log matrixA matrixB pre (complete (coord p 0))
  have final : (e.execution.finalState thread).events=snapshot.output.final.events :=
    congrArg MachineState.events snapshot.completedRun
  have producerFinal : (e.execution.finalState (coord p 0)).events=producerSnapshot.output.final.events :=
    congrArg MachineState.events producerSnapshot.completedRun
  have sourceCta : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
    rw [final];exact cta false
  have sourceProducerCta : sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
      [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
        producerLog.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2) := by
    rw [producerFinal];exact producerCta false
  have sourceProducerArrivals : sourceArrivals (e.execution.finalState (coord p 0)).events=
      (if producerFlag p (coord p 0) then [sourceArrivalAt p (coord p 0) 0 13,sourceArrivalAt p (coord p 0) 1 16] else [])++
        producerLog.flatMap (fun iteration=>refillArrivalLog p (coord p 0) producerSnapshot.entry.tripCount
          (producerFlag p (coord p 0)) (iteration.1,iteration.2+6)) := by
    rw [producerFinal];exact producerArrivals
  have agree:=graph_loaded_trip_counts_agree p profile initial matrixA matrixB pre e w constraints complete admission
    thread (coord p 0) snapshot producerSnapshot positive
  have producerLength : producerLog.length=producerSnapshot.entry.tripCount.toNat := by
    rw [producerTests.from_zero_length]
    omega
  have sourceLength : log.length=producerSnapshot.entry.tripCount.toNat := by
    rw [tests.from_zero_length,agree]
    omega
  have producer : producerFlag p (coord p 0)=true := by
    apply (producer_iff_thread_zero p (coord p 0)).mpr
    rfl
  refine ⟨log,tests,actual,sourceCta,?_⟩
  intro counter clock member
  obtain ⟨ordinal,here⟩:=List.mem_iff_getElem?.mp member
  have bound:=(List.getElem?_eq_some_iff.mp here).1
  have item:=(List.getElem?_eq_some_iff.mp here).2
  have counterIndex:=tests.from_zero_counter_at ordinal bound
  rw [item] at counterIndex
  change counter.toNat=ordinal at counterIndex
  have inside : counter.toNat<producerSnapshot.entry.tripCount.toNat := by
    rw [counterIndex]
    rwa [sourceLength] at bound
  by_cases active : refillFlag counter producerSnapshot.entry.tripCount=true
  · have producerBound : counter.toNat<producerLog.length:=by rw [producerLength];exact inside
    let producerIteration:=producerLog[counter.toNat]'producerBound
    have producerCounter : producerIteration.1.toNat=counter.toNat :=
      producerTests.from_zero_counter_at counter.toNat producerBound
    have counterEq : producerIteration.1=counter:=BitVec.eq_of_toNat_eq producerCounter
    have pairEq : producerIteration=(counter,producerIteration.2):=Prod.ext counterEq rfl
    have producerMember : (counter,producerIteration.2)∈producerLog := by
      rw [←pairEq]
      exact List.getElem_mem producerBound
    obtain ⟨waitId,instruction,refill,waitHere,difference,refillHere,before,upper⟩:=
      graph_annotated_refilled_wait_phase_upper_bound_of_causal_facts p profile initial matrixA matrixB pre e w constraints admitted complete
        admission thread snapshot.entry.tripCount producerSnapshot.entry.tripCount log producerLog tests
        producerTests sourceCta sourceProducerCta sourceProducerArrivals counter clock producerIteration.2
        member producerMember (actual (counter,clock) member) (by simp [producer,active]) positive range
    have lower:=graph_annotated_source_wait_phase_lower_bound_of_causal_facts p profile initial matrixA matrixB pre e w constraints admitted
      complete admission thread snapshot.entry.tripCount log tests actual sourceCta
      counter clock member waitId instruction waitHere difference
    exact ⟨waitId,instruction,waitHere,difference,Nat.le_antisymm upper lower⟩
  · have last : producerSnapshot.entry.tripCount.toNat ≤ counter.toNat+2 := by
      by_contra earlier
      have more : counter.toNat+2<producerSnapshot.entry.tripCount.toNat:=by omega
      exact active ((refill_continues_nat counter producerSnapshot.entry.tripCount range inside).mpr more)
    obtain ⟨waitId,instruction,waitHere,waitRecord,difference⟩:=
      SourceControlIteration.successful_wait_graph p profile initial e w admitted complete thread
        snapshot.entry.tripCount (producerFlag p thread) (counter,clock) (actual (counter,clock) member)
    obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers waitId
      (successfulAcquireRecord p thread counter) waitRecord
    have upper:=graph_last_tiles_wait_phase_upper_bound_of_causal_facts p profile initial matrixA matrixB pre e w constraints complete admission
      producerSnapshot positive range thread counter inside last waitId object index position waitRecord
    have lower:=graph_annotated_source_wait_phase_lower_bound_of_causal_facts p profile initial matrixA matrixB pre e w constraints admitted
      complete admission thread snapshot.entry.tripCount log tests actual sourceCta
      counter clock member waitId instruction waitHere difference
    exact ⟨waitId,instruction,waitHere,difference,Nat.le_antisymm upper lower⟩


theorem graph_complete_source_wait_phases_universal_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (positive : 2 ≤ producerSnapshot.entry.tripCount.toNat)
    (range : producerSnapshot.entry.tripCount.toNat ≤ 2^27) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (∀ iteration∈log,SourceControlIteration p initial profile thread (e.execution.oracle thread)
        snapshot.entry.tripCount (producerFlag p thread) iteration) ∧
      sourceCtaPoints false (e.execution.finalState thread).events=
        [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
          log.map (fun iteration=>sourceCtaPoint p thread iteration.2) ∧
      ∀ counter clock,(counter,clock)∈log →
        ∀ waitId instruction,
          (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter instruction) →
          instruction+10=clock → w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  obtain ⟨log,tests,actual,cta,phases⟩:=graph_complete_source_wait_phases_of_causal_facts p profile initial matrixA matrixB pre e w
    constraints admitted complete admission thread snapshot producerSnapshot positive range
  refine ⟨log,tests,actual,cta,?_⟩
  intro counter clock member waitId instruction waitHere difference
  obtain ⟨chosen,chosenInstruction,chosenHere,chosenDifference,phase⟩:=phases counter clock member
  have sameInstruction : chosenInstruction=instruction:=by omega
  subst chosenInstruction
  let point : ProgramPoint:=⟨(geometry p).threadId thread,instruction,0,0⟩
  have firstPoint:=(w.graph e).program_point_of_event chosen
    (successfulAcquireEvent p thread counter instruction) point chosenHere rfl
  have secondPoint:=(w.graph e).program_point_of_event waitId
    (successfulAcquireEvent p thread counter instruction) point waitHere rfl
  have sameId:=constraints.programPoints chosen waitId point firstPoint secondPoint
  rw [←sameId]
  exact phase


theorem source_inventory_wait_phase_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (log : List SourceIteration) (tests : SourceIterationTrace p.slices 0 log)
    (cta : sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
      [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
        log.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2))
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈log)
    (waitId waitClock : Nat)
    (waitHere : (w.graph e).event? waitId=
      some (successfulAcquireEvent p (coord p 0) counter waitClock))
    (difference : waitClock+10=clock) :
    w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  have recovered:=snapshot.entry.fixed_inputs p initial profile a b pre (coord p 0)
    (e.execution.oracle (coord p 0))
  have original : snapshot.entry.tripCount=p.slices:=recovered.2.2.2
  have positive : 2≤snapshot.entry.tripCount.toNat := by
    rw [original]
    exact pre.atLeastTwoSlices
  have range : snapshot.entry.tripCount.toNat≤2^27 := by
    rw [original]
    exact pre_slice_bound p initial a b pre
  obtain ⟨oldLog,oldTests,oldActual,oldCta,phases⟩:=
    graph_complete_source_wait_phases_universal_of_causal_facts p profile initial a b pre e w
      constraints admitted complete admitted.instructions (coord p 0) snapshot snapshot positive range
  have oldTestsOriginal : SourceIterationTrace p.slices 0 oldLog := by
    simpa only [original] using oldTests
  have oldLength : oldLog.length=p.slices.toNat := by
    have length:=oldTestsOriginal.from_zero_length
    rw [max_eq_right (show 1≤p.slices.toNat by have h:=pre.atLeastTwoSlices;omega)] at length
    exact length
  have before : counter.toNat<p.slices.toNat :=
    tests.member_counter_bound (by change 0<p.slices.toNat;have h:=pre.atLeastTwoSlices;omega)
      (counter,clock) member
  have inside : counter.toNat<oldLog.length := by rw [oldLength];exact before
  let oldClock:=(oldLog[counter.toNat]'inside).2
  have oldCounter : (oldLog[counter.toNat]'inside).1=counter :=
    BitVec.eq_of_toNat_eq (oldTestsOriginal.from_zero_counter_at counter.toNat inside)
  have oldEntry : oldLog[counter.toNat]'inside=(counter,oldClock) :=
    Prod.ext oldCounter rfl
  have oldMember : (counter,oldClock)∈oldLog := by
    rw [←oldEntry]
    exact List.mem_iff_getElem?.mpr
      ⟨counter.toNat,List.getElem?_eq_getElem inside⟩
  have atOld:=annotated_cta_source_at_counter p profile initial e (coord p 0)
    snapshot.entry.tripCount oldLog oldTests oldCta counter oldClock oldMember
  have atNew:=annotated_cta_source_at_counter p profile initial e (coord p 0)
    p.slices log tests cta counter clock member
  have samePoint:=Option.some.inj (atOld.symm.trans atNew)
  have sameClock : oldClock=clock := congrArg
    (fun entry : ProgramPoint×BarrierUse=>entry.1.instruction) samePoint
  have chosen : (counter,clock)∈oldLog := by simpa only [sameClock] using oldMember
  exact phases counter clock chosen waitId waitClock waitHere difference


theorem source_copy_completed_phase_reached_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log) :
    ∃ (index : Nat) (state : MBarrierCounts),
      index ≤ (w.mbarriers.history (stageObject (generationStage site.1))).length ∧
      (w.mbarriers.state (stageObject (generationStage site.1)) index).active=some state ∧
      state.primary=site.1/2+1 := by
  have tileBound:=source_copy_site_tile_bound p profile initial a b pre e w inventory site member
  let counter:=BitVec.ofNat 32 site.1
  have word : counter.toNat=site.1 := by
    change site.1%4294967296=site.1
    apply Nat.mod_eq_of_lt
    have range:=p.slices.isLt
    omega
  have positive : 0 < p.slices.toNat := by have h:=pre.atLeastTwoSlices;omega
  obtain ⟨clock,inLog⟩:=inventory_counter_present inventory.trace positive counter (by omega)
  have control:=SourceMapControlIteration.to_source_control p initial profile (coord p 0)
    (e.execution.oracle (coord p 0)) p.slices true (counter,clock) (inventory.actual _ inLog)
  obtain ⟨waitId,waitClock,waitHere,waitRecord,difference⟩:=
    SourceControlIteration.successful_wait_graph p profile initial e w admitted complete
      (coord p 0) p.slices true (counter,clock) control
  have selected:=source_inventory_wait_phase_of_causal_facts p profile initial a b pre e w constraints admitted
    complete snapshot inventory.log inventory.trace inventory.cta counter clock inLog
      waitId waitClock waitHere difference
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers waitId
    (successfulAcquireRecord p (coord p 0) counter) waitRecord
  have expectedLayout : (w.graph e).layout
      (successfulAcquireRecord p (coord p 0) counter).address=
        some (stageObject (stageIndex counter)) :=
    barrier_object_layout p initial (coord p 0) (stageIndex counter)
  have objectEq:=Option.some.inj (layout.symm.trans expectedLayout)
  subst object
  have transition:=constraints.mbarriers.transition (stageObject (stageIndex counter))
    index waitId (successfulAcquireRecord p (coord p 0) counter) position waitRecord
  change (w.mbarriers.state (stageObject (stageIndex counter)) index).apply
    (w.mbarriers.selectedPhase waitId)
    (.wait ⟨.primary,.parity (phaseWord counter),true,none⟩)=_ at transition
  obtain ⟨state,active,checked,next⟩:=MBarrierLife.apply_wait_state _ _ _
    ⟨.primary,.parity (phaseWord counter),true,none⟩ transition
  have reached:=MBarrierLife.successful_primary_wait_precedes_current _ state
    (w.mbarriers.selectedPhase waitId) ⟨.primary,.parity (phaseWord counter),true,none⟩ rfl rfl checked
  have stage : stageIndex counter=generationStage site.1 := by
    apply Fin.ext
    change counter.toNat%2=site.1%2
    rw [word]
  have bound : index ≤ (w.mbarriers.history (stageObject (stageIndex counter))).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp position).1
  rw [stage] at active bound
  exact ⟨index,state,bound,active,by rw [selected,word] at reached;omega⟩

theorem graph_completed_primary_boundary_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (phase last : Nat)
    (bound : last≤(w.mbarriers.history object).length)
    (current : MBarrierCounts) (active : (w.mbarriers.state object last).active=some current)
    (above : phase+1≤current.primary) :
    ∃ (boundary : Nat) (state : MBarrierCounts),
      boundary ≤ last ∧ (w.mbarriers.state object boundary).active=some state ∧
      state.primary=phase+1 ∧ state.pending=1 ∧ state.transactions=0 ∧
          ∃ previous : MBarrierCounts, 0 < boundary ∧
            (w.mbarriers.state object (boundary-1)).active=some previous ∧
            previous.primary=phase := by
  have reach : ∀ last,last≤(w.mbarriers.history object).length →
      ∀ current : MBarrierCounts,(w.mbarriers.state object last).active=some current →
        phase+1≤current.primary →
        ∃ (boundary : Nat) (state : MBarrierCounts),
          boundary ≤ last ∧ (w.mbarriers.state object boundary).active=some state ∧
          state.primary=phase+1 ∧ state.pending=1 ∧ state.transactions=0 ∧
          ∃ previous : MBarrierCounts, 0 < boundary ∧
            (w.mbarriers.state object (boundary-1)).active=some previous ∧
            previous.primary=phase := by
    intro index
    induction index with
    | zero=>
      intro inside current active above
      rw [constraints.mbarriers.initial object] at active
      cases active
    | succ index ih=>
      intro inside current active above
      have oldInside : index < (w.mbarriers.history object).length := by omega
      let id:=(w.mbarriers.history object)[index]'oldInside
      have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
        List.getElem?_eq_getElem oldInside
      obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
      have transition:=constraints.mbarriers.transition object index id record position found
      have earlier (before : MBarrierCounts)
          (beforeActive : (w.mbarriers.state object index).active=some before)
          (beforeAbove : phase+1≤before.primary) :
          ∃ (boundary : Nat) (state : MBarrierCounts),
            boundary ≤ index+1 ∧ (w.mbarriers.state object boundary).active=some state ∧
            state.primary=phase+1 ∧ state.pending=1 ∧ state.transactions=0 ∧
          ∃ previous : MBarrierCounts, 0 < boundary ∧
            (w.mbarriers.state object (boundary-1)).active=some previous ∧
            previous.primary=phase := by
        obtain ⟨boundary,state,limit,stateActive,number,pending,transactions,entry⟩:=
          ih (by omega) before beforeActive beforeAbove
        exact ⟨boundary,state,by omega,stateActive,number,pending,transactions,entry⟩
      have updated (update : MBarrierCountUpdate)
          (operation : record.operation=.update update none) :
          ∃ (boundary : Nat) (state : MBarrierCounts),
            boundary ≤ index+1 ∧ (w.mbarriers.state object boundary).active=some state ∧
            state.primary=phase+1 ∧ state.pending=1 ∧ state.transactions=0 ∧
          ∃ previous : MBarrierCounts, 0 < boundary ∧
            (w.mbarriers.state object (boundary-1)).active=some previous ∧
            previous.primary=phase := by
        have changed:=transition
        rw [operation] at changed
        obtain ⟨before,result,beforeActive,success,nextActive⟩:=MBarrierLife.apply_update_data
          _ _ (w.mbarriers.selectedPhase id) update none changed
        have resultEq:=Option.some.inj (nextActive.symm.trans active)
        subst result
        rcases MBarrierCounts.update_primary_cases before current update success with kept | advanced
        · apply earlier before beforeActive
          omega
        · by_cases oldEnough : phase+1≤before.primary
          · exact earlier before beforeActive oldEnough
          · have exactPhase : current.primary=phase+1 := by omega
            have historyCounts:=graph_barrier_history_count_invariant_of_causal_facts p profile initial a b pre
              e w constraints complete object (index+1) inside
            have counts : BarrierCountInvariant
                (barrierHistoryArrivals (w.graph e) w.mbarriers object (index+1)) current := by
              simpa only [BarrierHistoryCountInvariant,active] using historyCounts
            have expected : current.expected=1:=counts.2.1
            exact ⟨index+1,current,Nat.le_refl _,active,exactPhase,
              advanced.2.2.trans expected,advanced.2.1, before,by omega,by simpa using beforeActive,by omega⟩
      rcases graph_mbarrier_record_shape p profile initial a b pre e w complete id record found with
        ⟨thread,point,here,shape⟩ | completion
      · cases shape with
        | «initialize» stage producer identity=>
          obtain ⟨state,old,initialized,nextActive⟩:=MBarrierLife.apply_initialize_data
            _ _ (w.mbarriers.selectedPhase id) .v0 1 transition
          have known : MBarrierCounts.initialize .v0 1=.ok ⟨.v0,0,0,1,1,0,false,0⟩:=rfl
          have stateEq:=Except.ok.inj (initialized.symm.trans known)
          have resultEq:=Option.some.inj (nextActive.symm.trans active)
          rw [←resultEq,stateEq] at above
          change phase+1≤0 at above
          omega
        | arrive stage producer identity=>
          exact updated (.arrive 1 false 2304 false) rfl
        | wait counter success=>
          obtain ⟨state,old,checked,nextEq⟩:=MBarrierLife.apply_wait_state
            _ _ (w.mbarriers.selectedPhase id) _ transition
          rw [nextEq] at active
          exact earlier current active above
      · obtain ⟨bytes,operation,semantics,scope⟩:=completion
        exact updated (.completeTx bytes) operation
  exact reach last bound current active above


theorem source_tma_acquiring_wait_not_before_own_issue_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8)
    (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (byte : PhysicalByte) (value : SymbolicByte) (effect waitId issue : Nat)
    (address : ByteAddress)
    (acquired : (w.graph e).bulkAcquiringCompletion w.mbarriers effect waitId)
    (write : (w.graph e).toByteGraph.writes effect byte value)
    (access : (w.graph e).accessesAddress effect address byte)
    (asyncProxy : (w.graph e).memoryProxy effect .async)
    (ownData : (w.graph e).asyncIssueOrder issue effect) :
    ¬ (w.graph e).po waitId issue := by
  intro before
  have selfCause:=(w.graph e).bulk_buffer_reuse_after_acquire w.barriers w.mbarriers byte
    effect waitId issue effect address acquired access access asyncProxy asyncProxy
    ((w.graph e).async_effect_same_cta_self issue effect ownData.1) before ownData
  have selfCoherence:=constraints.coherence effect effect byte value value write write selfCause
  exact constraints.coherenceStructure.1 byte (.event effect) selfCoherence


theorem source_completion_phase_ne_wait_before_issue_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8)
    (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (issuer thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (issue completion completionIndex waitId waitIndex waitClock effect : Nat)
    (point : ProgramPoint) (issueRecord : AsyncIssueRecord) (state : MBarrierCounts)
    (byte : PhysicalByte) (value : SymbolicByte) (address : ByteAddress)
    (issueHere : (w.graph e).asyncIssue? issue=some (point,issueRecord))
    (emitter : point.thread=(geometry p).threadId issuer)
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (completionPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) completionIndex completion)
    (completionActive : (w.mbarriers.state (stageObject (stageIndex counter)) completionIndex).active=some state)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) waitIndex waitId)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock))
    (write : (w.graph e).toByteGraph.writes effect byte value)
    (access : (w.graph e).accessesAddress effect address byte)
    (asyncProxy : (w.graph e).memoryProxy effect .async)
    (ownData : (w.graph e).asyncIssueOrder issue effect)
    (before : (w.graph e).po waitId issue) :
    state.primary ≠ w.mbarriers.selectedPhase waitId := by
  intro phase
  obtain ⟨observed,inScope⟩:=source_completion_observed_by_matching_wait_of_causal_facts
    p profile initial matrixA matrixB pre e w constraints complete issuer thread counter
    issue completion completionIndex waitId waitIndex waitClock point issueRecord state
    issueHere emitter own completionPosition completionActive waitPosition waitHere phase
  have memory : ((w.graph e).memory? effect).isSome:=ownData.2.1
  have acquired:=source_effect_acquiring_completion p profile initial e w thread counter
    issue effect waitId waitClock ownData.1 memory observed inScope waitHere
  exact source_tma_acquiring_wait_not_before_own_issue_of_causal_facts
    p profile initial matrixA matrixB pre e w constraints complete byte value effect waitId issue
    address acquired write access asyncProxy ownData before


theorem source_copy_completion_phase_lower_bound_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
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
  have phase:=source_inventory_wait_phase_of_causal_facts p profile initial a b pre e w constraints admitted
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
  have data:=SourceMapControlIteration.refill_source_access_constructors p profile initial a b pre
    e admitted complete (coord p 0) p.slices true (counter,clock)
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
  have impossible:=source_completion_phase_ne_wait_before_issue_of_causal_facts p profile initial a b pre e w
    constraints complete (coord p 0) (coord p 0) earlier issue completion completionIndex
    waitId waitIndex waitClock effect point record state byte value address
    issueHere rfl own position active waitPosition waitHere write access asyncProxy ownData before
  exact impossible observedPhase.symm


theorem SourceCompletionEntry.before_boundary_key_of_causal_facts
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    {inventory : SourceCopyInventory p profile initial e w} {completion : Nat}
    (entry : SourceCompletionEntry inventory completion)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (stage : Fin 2) (phase boundary : Nat) (previous : MBarrierCounts)
    (bound : boundary ≤ (w.mbarriers.history (stageObject stage)).length)
    (previousActive : (w.mbarriers.state (stageObject stage) (boundary-1)).active=some previous)
    (previousPhase : previous.primary=phase)
    (index : Nat)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers (stageObject stage) index completion)
    (before : index < boundary) :
    (entry.site.1,entry.site.2.1)∈stageCopyKeys stage (phase+1) := by
  obtain ⟨record,found,layout,qualifiers⟩:=
    constraints.mbarriers.entries (stageObject stage) index completion position
  have equal:=Option.some.inj (found.symm.trans entry.found)
  subst record
  have actualLayout : (w.graph e).layout entry.record.address=
      some (stageObject (generationStage entry.site.1)) := by
    rw [entry.address]
    exact barrier_object_layout p initial (coord p 0) (generationStage entry.site.1)
  have stageEq : generationStage entry.site.1=stage :=
    stage_object_injective (Option.some.inj (actualLayout.symm.trans layout))
  have transition:=constraints.mbarriers.transition (stageObject stage)
    index completion entry.record position entry.found
  rw [entry.operation] at transition
  obtain ⟨state,result,active,updated,nextActive⟩:=
    MBarrierLife.apply_update_data _ _ _ (.completeTx (roleTransferBytes entry.site.2.1)) none transition
  obtain ⟨after,afterActive,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial a b pre e w complete)
    (stageObject stage) index (boundary-1) (by omega) (by omega) state active
  have afterEq:=Option.some.inj (afterActive.symm.trans previousActive)
  subst after
  have sitePosition:=position
  have siteActive:=active
  rw [←stageEq] at sitePosition siteActive
  have lower:=source_copy_completion_phase_lower_bound_of_causal_facts p profile initial a b pre e w
    constraints admitted complete snapshot inventory.log inventory.trace inventory.actual
    inventory.cta entry.site entry.member entry.issue completion index state
    entry.issueEvent entry.own sitePosition siteActive
  apply (stage_copy_key_mem stage (phase+1) entry.site.1 entry.site.2.1).mpr
  have parity:=congrArg Fin.val stageEq
  change entry.site.1%2=stage.val at parity
  exact ⟨entry.site.1/2,by omega,by omega⟩


theorem graph_barrier_history_debit_ledger_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (last : Nat)
    (bound : last ≤ (w.mbarriers.history object).length) :
    barrierHistoryTransactions (w.graph e) w.mbarriers object last+
      (barrierHistoryCompletionBytes (w.graph e) w.mbarriers object last : Int)=
        2304*(barrierHistoryArrivals (w.graph e) w.mbarriers object last : Int) := by
  revert bound
  induction last with
  | zero=> intro bound; rfl
  | succ index ih=>
    intro bound
    have inside : index < (w.mbarriers.history object).length := by omega
    let id:=(w.mbarriers.history object)[index]'inside
    have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
      List.getElem?_eq_getElem inside
    obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have step : barrierTransactionDelta (w.graph e) id+
        (barrierCompletionBytes (w.graph e) id : Int)=
          2304*(barrierArrivalDelta (w.graph e) id : Int) := by
      rcases graph_mbarrier_record_shape p profile initial a b pre e w complete id record found with
        ⟨thread,point,here,shape⟩ | completion
      · cases shape <;> simp [barrierTransactionDelta,barrierCompletionBytes,
          barrierArrivalDelta,found]
      · obtain ⟨bytes,operation,semantics,scope⟩:=completion
        simp [barrierTransactionDelta,barrierCompletionBytes,
          barrierArrivalDelta,found,operation]
    have old:=ih (by omega)
    change (w.mbarriers.history object)[index]?=some id at position
    simp only [barrierHistoryTransactions,barrierHistoryCompletionBytes,
      barrierHistoryArrivals,position]
    push_cast
    omega

theorem graph_barrier_history_transaction_invariant_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8)
    (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (index : Nat)
    (bound : index≤(w.mbarriers.history object).length) :
    BarrierHistoryTransactionInvariant
      (barrierHistoryTransactions (w.graph e) w.mbarriers object index)
      (w.mbarriers.state object index) := by
  revert bound
  induction index with
  | zero=>
    intro bound
    rw [constraints.mbarriers.initial object]
    rfl
  | succ index ih=>
    intro bound
    let graph:=w.graph e
    let balance:=barrierHistoryTransactions graph w.mbarriers object index
    have inside : index<(w.mbarriers.history object).length := by omega
    let id:=(w.mbarriers.history object)[index]'inside
    have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
      List.getElem?_eq_getElem inside
    have lookup:=position
    change (w.mbarriers.history object)[index]?=some id at lookup
    have counted : barrierHistoryTransactions graph w.mbarriers object (index+1)=
        balance+barrierTransactionDelta graph id := by
      change balance+(match (w.mbarriers.history object)[index]? with
        | some entry=>barrierTransactionDelta graph entry | none=>0)=_
      rw [lookup]
    have before : BarrierHistoryTransactionInvariant balance (w.mbarriers.state object index):=
      ih (by omega)
    obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have transition:=constraints.mbarriers.transition object index id record position found
    rcases graph_mbarrier_record_shape p profile initial matrixA matrixB pre e w complete id record found with
      ⟨thread,point,here,shape⟩ | completion
    · cases shape with
      | «initialize» stage producer identity=>
        have delta : barrierTransactionDelta graph id=0 := by
          simp [barrierTransactionDelta,graph,found]
        obtain ⟨state,active,initialized,nextActive⟩:=MBarrierLife.apply_initialize_data
          _ _ (w.mbarriers.selectedPhase id) .v0 1 transition
        have beforeZero : balance=0 := by
          simpa only [BarrierHistoryTransactionInvariant,active] using before
        have known : MBarrierCounts.initialize .v0 1=.ok ⟨.v0,0,0,1,1,0,false,0⟩:=rfl
        have stateEq:=Except.ok.inj (initialized.symm.trans known)
        rw [BarrierHistoryTransactionInvariant,nextActive,counted,delta,beforeZero,stateEq]
        rfl
      | arrive stage producer identity=>
        have delta : barrierTransactionDelta graph id=2304 := by
          simp [barrierTransactionDelta,graph,found]
        obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
          _ _ (w.mbarriers.selectedPhase id) (.arrive 1 false 2304 false) none transition
        have old : state.transactions=balance := by
          simpa only [BarrierHistoryTransactionInvariant,active] using before
        rw [BarrierHistoryTransactionInvariant,nextActive,counted,delta]
        exact (MBarrierCounts.arrive_transactions state result 1 2304 false updated).trans
          (by rw [old];omega)
      | wait counter success=>
        have delta : barrierTransactionDelta graph id=0 := by
          simp [barrierTransactionDelta,graph,found]
        obtain ⟨state,active,checked,nextEq⟩:=MBarrierLife.apply_wait_state
          _ _ (w.mbarriers.selectedPhase id) _ transition
        rw [nextEq,counted,delta,Int.add_zero]
        exact before
    · obtain ⟨bytes,operation,semantics,scope⟩:=completion
      have delta : barrierTransactionDelta graph id=-(bytes:Int) := by
        simp [barrierTransactionDelta,graph,found,operation]
      rw [operation] at transition
      obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
        _ _ (w.mbarriers.selectedPhase id) (.completeTx bytes) none transition
      have old : state.transactions=balance := by
        simpa only [BarrierHistoryTransactionInvariant,active] using before
      rw [BarrierHistoryTransactionInvariant,nextActive,counted,delta]
      exact (MBarrierCounts.complete_tx_transactions state result bytes updated).trans
        (by rw [old,sub_eq_add_neg])


theorem graph_completed_boundary_budget_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (phase boundary : Nat)
    (bound : boundary ≤ (w.mbarriers.history object).length)
    (state : MBarrierCounts)
    (active : (w.mbarriers.state object boundary).active=some state)
    (number : state.primary=phase+1) (pending : state.pending=1)
    (transactions : state.transactions=0) :
    barrierHistoryCompletionBytes (w.graph e) w.mbarriers object boundary=
      2304*(phase+1) := by
  have counted:=graph_barrier_history_count_invariant_of_causal_facts p profile initial a b pre
    e w constraints complete object boundary bound
  have counts : BarrierCountInvariant
      (barrierHistoryArrivals (w.graph e) w.mbarriers object boundary) state := by
    simpa only [BarrierHistoryCountInvariant,active] using counted
  have arrivals : barrierHistoryArrivals (w.graph e) w.mbarriers object boundary=phase+1 := by
    have balance:=counts.2.2.2
    omega
  have transactionInvariant:=graph_barrier_history_transaction_invariant_of_causal_facts p profile initial a b pre
    e w constraints complete object boundary bound
  have balance : state.transactions=
      barrierHistoryTransactions (w.graph e) w.mbarriers object boundary := by
    simpa only [BarrierHistoryTransactionInvariant,active] using transactionInvariant
  have ledger:=graph_barrier_history_debit_ledger_of_causal_facts p profile initial a b pre
    e w constraints complete object boundary bound
  rw [←balance,transactions,arrivals] at ledger
  push_cast at ledger
  omega


theorem source_completion_entry_key_injective_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (inventory : SourceCopyInventory p profile initial e w)
    (first last : Nat) (left : SourceCompletionEntry inventory first)
    (right : SourceCompletionEntry inventory last)
    (equal : (left.site.1,left.site.2.1)=(right.site.1,right.site.2.1)) : first=last := by
  have sameSite:=source_copy_site_eq_of_key p (coord p 0) p.slices inventory.log
    inventory.trace pre.atLeastTwoSlices (pre_slice_bound p initial a b pre)
    left.site right.site left.member right.member equal
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),left.site.2.2,0,0⟩
  have leftPoint : (w.graph e).programPoint left.issue=some point :=
    (w.graph e).program_point_of_event left.issue _ point left.issueEvent rfl
  have rightEvent : (w.graph e).event? right.issue=some (left.site.event p (coord p 0)) := by
    rw [sameSite]
    exact right.issueEvent
  have rightPoint : (w.graph e).programPoint right.issue=some point :=
    (w.graph e).program_point_of_event right.issue _ point rightEvent rfl
  have sameIssue:=constraints.programPoints left.issue right.issue point leftPoint rightPoint
  have rightOwn:=right.own
  rw [←sameIssue] at rightOwn
  exact constraints.bulkCompletion.unique left.issue first last left.own rightOwn


theorem source_completed_budget_covers_keys_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (stage : Fin 2) (phase boundary : Nat)
    (bound : boundary ≤ (w.mbarriers.history (stageObject stage)).length)
    (state previous : MBarrierCounts)
    (active : (w.mbarriers.state (stageObject stage) boundary).active=some state)
    (number : state.primary=phase+1) (pending : state.pending=1)
    (transactions : state.transactions=0)
    (previousActive : (w.mbarriers.state (stageObject stage) (boundary-1)).active=some previous)
    (previousPhase : previous.primary=phase) :
    ∀ key∈stageCopyKeys stage (phase+1),
      ∃ (completion : Nat) (entry : SourceCompletionEntry inventory completion),
        completion∈completedPrefixEvents (w.graph e) w.mbarriers (stageObject stage) boundary ∧
        (entry.site.1,entry.site.2.1)=key := by
  classical
  let events:=completedPrefixEvents (w.graph e) w.mbarriers (stageObject stage) boundary
  have existsEntry : ∀ id∈events,Nonempty (SourceCompletionEntry inventory id) := by
    intro id member
    obtain ⟨index,before,position,positive⟩:=completed_prefix_event_position
      (w.graph e) w.mbarriers (stageObject stage) boundary id member
    exact source_completion_entry_exists p profile initial a b pre e w complete inventory id positive
  let entry : ∀ id∈events,SourceCompletionEntry inventory id :=
    fun id member=>Classical.choice (existsEntry id member)
  let key : Nat → Nat×Fin 2:=fun id=>if member : id∈events then
    ((entry id member).site.1,(entry id member).site.2.1) else (0,0)
  have keyAt : ∀ id (member : id∈events),
      key id=((entry id member).site.1,(entry id member).site.2.1) := by
    intro id member
    simp only [key,dif_pos member]
  have injective : Set.InjOn key (events : Set Nat) := by
    intro first left last right equal
    rw [keyAt first left,keyAt last right] at equal
    exact source_completion_entry_key_injective_of_causal_facts p profile initial a b pre e w constraints
      inventory first last (entry first left) (entry last right) equal
  have subset : events.image key⊆stageCopyKeys stage (phase+1) := by
    intro value member
    obtain ⟨id,inside,rfl⟩:=Finset.mem_image.mp member
    rw [keyAt id inside]
    obtain ⟨index,before,position,positive⟩:=completed_prefix_event_position
      (w.graph e) w.mbarriers (stageObject stage) boundary id inside
    exact (entry id inside).before_boundary_key_of_causal_facts a b pre constraints admitted complete snapshot
      stage phase boundary previous bound previousActive previousPhase index position before
  have weight : ∀ id∈events,roleTransferBytes (key id).2=barrierCompletionBytes (w.graph e) id := by
    intro id member
    rw [keyAt id member]
    exact (entry id member).bytes.symm
  have budget : (∑ value∈events.image key,roleTransferBytes value.2)=2304*(phase+1) := by
    rw [Finset.sum_image injective]
    calc
      (∑ id∈events,roleTransferBytes (key id).2)=
          ∑ id∈events,barrierCompletionBytes (w.graph e) id :=
        Finset.sum_congr rfl weight
      _=barrierHistoryCompletionBytes (w.graph e) w.mbarriers (stageObject stage) boundary :=
        completed_prefix_byte_sum (w.graph e) w.mbarriers constraints.mbarriers
          (stageObject stage) boundary bound
      _=2304*(phase+1) := graph_completed_boundary_budget_of_causal_facts p profile initial a b pre e w
        constraints complete (stageObject stage) phase boundary bound state active number pending transactions
  have saturated:=source_copy_budget_saturation (events.image key) (stageCopyKeys stage (phase+1))
    subset (budget.trans (stage_copy_budget stage (phase+1)).symm)
  intro value member
  rw [←saturated] at member
  obtain ⟨id,inside,equal⟩:=Finset.mem_image.mp member
  exact ⟨id,entry id inside,inside,(keyAt id inside).symm.trans equal⟩


theorem source_copy_completion_phase_of_completed_phase_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (issue completion completionIndex : Nat) (completionState : MBarrierCounts)
    (issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (completionPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (generationStage site.1)) completionIndex completion)
    (completionActive : (w.mbarriers.state (stageObject (generationStage site.1))
      completionIndex).active=some completionState)
    (reachedIndex : Nat) (reachedState : MBarrierCounts)
    (reachedBound : reachedIndex ≤ (w.mbarriers.history (stageObject (generationStage site.1))).length)
    (reachedActive : (w.mbarriers.state (stageObject (generationStage site.1))
      reachedIndex).active=some reachedState)
    (reachedPhase : reachedState.primary=site.1/2+1) :
    completionState.primary=site.1/2 := by
  obtain ⟨boundary,state,limit,active,number,pending,transactions,
    previous,positive,previousActive,previousPhase⟩:=
    graph_completed_primary_boundary_of_causal_facts p profile initial a b pre e w constraints complete
      (stageObject (generationStage site.1)) (site.1/2) reachedIndex reachedBound
      reachedState reachedActive (by omega)
  have bound : boundary ≤ (w.mbarriers.history (stageObject (generationStage site.1))).length := by omega
  have keyMember : (site.1,site.2.1)∈stageCopyKeys (generationStage site.1) (site.1/2+1) := by
    apply (stage_copy_key_mem _ _ _ _).mpr
    refine ⟨site.1/2,by omega,?_⟩
    change site.1=2*(site.1/2)+site.1%2
    omega
  obtain ⟨credited,entry,inPrefix,keyEq⟩:=source_completed_budget_covers_keys_of_causal_facts
    p profile initial a b pre e w constraints admitted complete snapshot inventory
      (generationStage site.1) (site.1/2) boundary bound state previous active number
      pending transactions previousActive previousPhase _ keyMember
  have sameSite:=source_copy_site_eq_of_key p (coord p 0) p.slices inventory.log
    inventory.trace pre.atLeastTwoSlices (pre_slice_bound p initial a b pre)
    entry.site site entry.member member keyEq
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩
  have targetPoint : (w.graph e).programPoint issue=some point :=
    (w.graph e).program_point_of_event issue _ point issueEvent rfl
  have creditedEvent : (w.graph e).event? entry.issue=some (site.event p (coord p 0)) := by
    rw [←sameSite]
    exact entry.issueEvent
  have creditedPoint : (w.graph e).programPoint entry.issue=some point :=
    (w.graph e).program_point_of_event entry.issue _ point creditedEvent rfl
  have sameIssue:=constraints.programPoints entry.issue issue point creditedPoint targetPoint
  have creditedOwn:=entry.own
  rw [sameIssue] at creditedOwn
  have sameCompletion:=constraints.bulkCompletion.unique issue credited completion creditedOwn own
  obtain ⟨index,before,position,creditPositive⟩:=completed_prefix_event_position
    (w.graph e) w.mbarriers (stageObject (generationStage site.1)) boundary credited inPrefix
  have sameIndex : completionIndex=index :=
    (constraints.mbarriers.uniqueHistory (stageObject (generationStage site.1))).eq_of_getElem?_eq
      (List.getElem?_eq_some_iff.mp completionPosition).1
      (by rw [completionPosition,position,sameCompletion])
  have beforeBoundary : completionIndex ≤ boundary-1 := by omega
  obtain ⟨after,afterActive,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial a b pre e w complete)
    (stageObject (generationStage site.1)) completionIndex (boundary-1)
    beforeBoundary (by omega) completionState completionActive
  have sameState:=Option.some.inj (afterActive.symm.trans previousActive)
  subst after
  have lower:=source_copy_completion_phase_lower_bound_of_causal_facts p profile initial a b pre e w
    constraints admitted complete snapshot inventory.log inventory.trace inventory.actual inventory.cta
    site member issue completion completionIndex completionState issueEvent own
    completionPosition completionActive
  omega


theorem source_copy_completion_phase_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (issue completion completionIndex : Nat) (state : MBarrierCounts)
    (issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (generationStage site.1)) completionIndex completion)
    (active : (w.mbarriers.state (stageObject (generationStage site.1))
      completionIndex).active=some state) :
    state.primary=site.1/2 := by
  obtain ⟨reachedIndex,reachedState,bound,reachedActive,reachedPhase⟩:=
    source_copy_completed_phase_reached_of_causal_facts p profile initial a b pre e w constraints admitted
      complete snapshot inventory site member
  exact source_copy_completion_phase_of_completed_phase_of_causal_facts p profile initial a b pre e w
    constraints admitted complete snapshot inventory site member issue completion completionIndex
    state issueEvent own position active reachedIndex reachedState bound reachedActive reachedPhase


theorem source_copy_own_history_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (issue : Nat) (issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0))) :
    ∃ (completion index : Nat) (state : MBarrierCounts),
      (w.graph e).bulkCompleteTxOf issue completion ∧
      ExecutionGraph.mbarrierPosition w.mbarriers (stageObject (generationStage site.1)) index completion ∧
      (w.mbarriers.state (stageObject (generationStage site.1)) index).active=some state ∧
      state.primary=site.1/2 := by
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩
  let record : AsyncIssueRecord:=
    ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
      .mbarrier (objectAddress p (coord p 0) (generationStage site.1))
        (roleTransferBytes site.2.1)⟩
  have issueHere : (w.graph e).asyncIssue? issue=some (point,record) := by
    simp only [ExecutionGraph.asyncIssue?,issueEvent,SourceCopySite.event,sourceCopyIssueAt,point,record]
  obtain ⟨completion,own⟩:=constraints.bulkCompletion.present issue point record
    (objectAddress p (coord p 0) (generationStage site.1)) (roleTransferBytes site.2.1) issueHere rfl
  have ownership:=own
  obtain ⟨actualPoint,actualRecord,address,bytes,control,actualHere,kind,effect,
    controlHere,controlAddress,operation,release,scope⟩:=ownership
  have pair:=Option.some.inj (actualHere.symm.trans issueHere)
  cases pair
  cases kind
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers completion control controlHere
  have actualLayout : (w.graph e).layout control.address=
      some (stageObject (generationStage site.1)) := by
    rw [controlAddress]
    exact barrier_object_layout p initial (coord p 0) (generationStage site.1)
  have objectEq:=Option.some.inj (layout.symm.trans actualLayout)
  subst object
  have transition:=constraints.mbarriers.transition (stageObject (generationStage site.1))
    index completion control position controlHere
  rw [operation] at transition
  obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data _ _ _
    (.completeTx (roleTransferBytes site.2.1)) none transition
  exact ⟨completion,index,state,own,position,active,
    source_copy_completion_phase_of_causal_facts p profile initial a b pre e w constraints admitted complete
      snapshot inventory site member issue completion index state issueEvent own position active⟩


theorem source_producer_wait_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (counter : BitVec 32) (before : counter.toNat < p.slices.toNat) :
    ∃ clock waitId waitClock waitIndex,
      (counter,clock)∈inventory.log ∧
      (w.graph e).event? waitId=some (successfulAcquireEvent p (coord p 0) counter waitClock) ∧
      waitClock+10=clock ∧
      ExecutionGraph.mbarrierPosition w.mbarriers (stageObject (stageIndex counter)) waitIndex waitId ∧
      w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  have length:=inventory.trace.from_zero_length
  have positive:=pre.atLeastTwoSlices
  rw [max_eq_right (show 1 ≤ p.slices.toNat by omega)] at length
  have inside : counter.toNat < inventory.log.length := by omega
  let clock:=(inventory.log[counter.toNat]'inside).2
  have word : (inventory.log[counter.toNat]'inside).1=counter :=
    BitVec.eq_of_toNat_eq (inventory.trace.from_zero_counter_at counter.toNat inside)
  have entry : inventory.log[counter.toNat]'inside=(counter,clock):=Prod.ext word rfl
  have inLog : (counter,clock)∈inventory.log := by
    rw [←entry]
    exact List.mem_iff_getElem?.mpr ⟨counter.toNat,List.getElem?_eq_getElem inside⟩
  have control:=SourceMapControlIteration.to_source_control p initial profile (coord p 0)
    (e.execution.oracle (coord p 0)) p.slices true (counter,clock) (inventory.actual _ inLog)
  obtain ⟨waitId,waitClock,waitHere,waitRecord,difference⟩:=
    SourceControlIteration.successful_wait_graph p profile initial e w admitted complete
      (coord p 0) p.slices true (counter,clock) control
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers waitId
    (successfulAcquireRecord p (coord p 0) counter) waitRecord
  have expectedLayout : (w.graph e).layout
      (successfulAcquireRecord p (coord p 0) counter).address=
        some (stageObject (stageIndex counter)) :=
    barrier_object_layout p initial (coord p 0) (stageIndex counter)
  have same:=Option.some.inj (layout.symm.trans expectedLayout)
  subst object
  exact ⟨clock,waitId,waitClock,index,inLog,waitHere,difference,position,
    source_inventory_wait_phase_of_causal_facts p profile initial a b pre e w constraints admitted complete
      snapshot inventory.log inventory.trace inventory.cta counter clock inLog waitId waitClock waitHere difference⟩


theorem source_ordered_copy_effects_cause_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (first last : SourceCopySite)
    (firstMember : first∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (lastMember : last∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (stage : generationStage first.1=generationStage last.1)
    (ordered : first.1 < last.1)
    (firstIssue lastIssue firstEffect lastEffect : Nat)
    (firstHere : (w.graph e).event? firstIssue=some (first.event p (coord p 0)))
    (lastHere : (w.graph e).event? lastIssue=some (last.event p (coord p 0)))
    (effectOf : (w.graph e).asyncEffectOf firstIssue firstEffect)
    (hasMemory : ((w.graph e).memory? firstEffect).isSome)
    (laterData : (w.graph e).asyncIssueOrder lastIssue lastEffect)
    (byte : PhysicalByte) (address : ByteAddress)
    (firstAccess : (w.graph e).accessesAddress firstEffect address byte)
    (lastAccess : (w.graph e).accessesAddress lastEffect address byte)
    (firstProxy : (w.graph e).memoryProxy firstEffect .async)
    (lastProxy : (w.graph e).memoryProxy lastEffect .async)
    (sameCTA : (w.graph e).sameCTA firstEffect lastEffect) :
    w.cause e byte firstEffect lastEffect := by
  have firstBound:=source_copy_site_tile_bound p profile initial a b pre e w inventory first firstMember
  let counter:=BitVec.ofNat 32 first.1
  have word : counter.toNat=first.1 := by
    change first.1%4294967296=first.1
    apply Nat.mod_eq_of_lt
    have range:=p.slices.isLt
    omega
  obtain ⟨clock,waitId,waitClock,waitIndex,inLog,waitHere,difference,waitPosition,selected⟩:=
    source_producer_wait_of_causal_facts p profile initial a b pre e w constraints admitted complete snapshot
      inventory counter (by omega)
  obtain ⟨completion,completionIndex,state,own,position,active,phase⟩:=
    source_copy_own_history_of_causal_facts p profile initial a b pre e w constraints admitted complete snapshot
      inventory first firstMember firstIssue firstHere
  have firstStage : generationStage first.1=stageIndex counter := by
    apply Fin.ext
    change first.1%2=counter.toNat%2
    rw [word]
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),first.2.2,0,0⟩
  let record : AsyncIssueRecord:=
    ⟨⟨(geometry p).threadId (coord p 0),first.2.2,0⟩,
      .mbarrier (objectAddress p (coord p 0) (generationStage first.1)) (roleTransferBytes first.2.1)⟩
  have issueHere : (w.graph e).asyncIssue? firstIssue=some (point,record) := by
    simp only [ExecutionGraph.asyncIssue?,firstHere,SourceCopySite.event,sourceCopyIssueAt,point,record]
  rw [firstStage] at position active
  obtain ⟨observed,inScope⟩:=source_completion_observed_by_matching_wait_of_causal_facts p profile initial a b pre
    e w constraints complete (coord p 0) (coord p 0) counter firstIssue completion completionIndex
      waitId waitIndex waitClock point record state issueHere rfl own position active waitPosition
      waitHere (by rw [phase,selected,word])
  have acquired:=source_effect_acquiring_completion p profile initial e w (coord p 0) counter
    firstIssue firstEffect waitId waitClock effectOf hasMemory observed inScope waitHere
  have parity:=congrArg Fin.val stage
  change first.1%2=last.1%2 at parity
  have later : 2 ≤ last.1 := by omega
  obtain ⟨lastCounter,lastClock,lastInLog,enabled,lastTile,lastClockEq⟩:=
    source_copy_site_refill p (coord p 0) p.slices inventory.log last lastMember later
  have pointLast : (w.graph e).programPoint lastIssue=some
      ⟨(geometry p).threadId (coord p 0),last.2.2,0,0⟩ :=
    (w.graph e).program_point_of_event lastIssue _ _ lastHere rfl
  have clocks:=source_inventory_clocks_ordered p profile initial a b pre e admitted complete
    inventory.log inventory.cta
  have before:=source_inventory_wait_before_refill_issue p profile initial e w p.slices inventory.log
    inventory.trace clocks counter lastCounter clock lastClock inLog lastInLog (by omega)
      last.2.1 waitId waitClock lastIssue last.2.2 waitHere difference pointLast lastClockEq
  exact (w.graph e).bulk_buffer_reuse_after_acquire w.barriers w.mbarriers byte
    firstEffect waitId lastIssue lastEffect address acquired firstAccess lastAccess firstProxy
      lastProxy sameCTA before laterData


#print axioms source_ordered_copy_effects_cause_of_causal_facts
end HopperMatmulParam
