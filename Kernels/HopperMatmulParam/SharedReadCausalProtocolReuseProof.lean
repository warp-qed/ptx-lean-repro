import Kernels.HopperMatmulParam.SourcePastWriteReadOrderProof
import Kernels.HopperMatmulParam.SourceFutureReadWriteOrderProof
import Kernels.HopperMatmulParam.SharedWgmmaInputCoverProof
import Kernels.HopperMatmulParam.TaggedSharedAccessConstructorProof
import Kernels.HopperMatmulParam.SourceCopyCausalProtocolReuseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
theorem source_consumer_inventory_wait_phase_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (log : List SourceIteration) (tests : SourceIterationTrace p.slices 0 log)
    (cta : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2))
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈log)
    (waitId waitClock : Nat)
    (waitHere : (w.graph e).event? waitId=
      some (successfulAcquireEvent p thread counter waitClock))
    (difference : waitClock+10=clock) :
    w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  have recovered:=snapshot.entry.fixed_inputs p initial profile a b pre thread
    (e.execution.oracle thread)
  have original : snapshot.entry.tripCount=p.slices:=recovered.2.2.2
  have producerRecovered:=producerSnapshot.entry.fixed_inputs p initial profile a b pre (coord p 0)
    (e.execution.oracle (coord p 0))
  have producerOriginal : producerSnapshot.entry.tripCount=p.slices:=producerRecovered.2.2.2
  have positive : 2≤producerSnapshot.entry.tripCount.toNat := by
    rw [producerOriginal]
    exact pre.atLeastTwoSlices
  have range : producerSnapshot.entry.tripCount.toNat≤2^27 := by
    rw [producerOriginal]
    exact pre_slice_bound p initial a b pre
  obtain ⟨oldLog,oldTests,oldActual,oldCta,phases⟩:=
    graph_complete_source_wait_phases_universal_of_causal_facts p profile initial a b pre e w
      constraints admitted complete admitted.instructions thread snapshot producerSnapshot positive range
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
  have atOld:=annotated_cta_source_at_counter p profile initial e thread
    snapshot.entry.tripCount oldLog oldTests oldCta counter oldClock oldMember
  have atNew:=annotated_cta_source_at_counter p profile initial e thread
    p.slices log tests cta counter clock member
  have samePoint:=Option.some.inj (atOld.symm.trans atNew)
  have sameClock : oldClock=clock := congrArg
    (fun entry : ProgramPoint×BarrierUse=>entry.1.instruction) samePoint
  have chosen : (counter,clock)∈oldLog := by simpa only [sameClock] using oldMember
  exact phases counter clock chosen waitId waitClock waitHere difference


theorem source_copy_observed_by_consumer_wait_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (issue completion completionIndex : Nat) (state : MBarrierCounts)
    (issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (generationStage site.1)) completionIndex completion)
    (active : (w.mbarriers.state (stageObject (generationStage site.1))
      completionIndex).active=some state)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (log : List SourceIteration) (tests : SourceIterationTrace p.slices 0 log)
    (cta : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2))
    (counter : BitVec 32) (clock : Nat) (inLog : (counter,clock)∈log)
    (tile : site.1=counter.toNat) (waitId waitClock waitIndex : Nat)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock))
    (difference : waitClock+10=clock)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) waitIndex waitId) :
    (w.graph e).observesBulkCompletion w.mbarriers issue waitId ∧
    (w.graph e).bulkReleaseCompletionInScope issue waitId := by
  have phase:=source_copy_completion_phase_of_causal_facts p profile initial a b pre e w constraints admitted
    complete producerSnapshot inventory site member issue completion completionIndex state
    issueEvent own position active
  have selected:=source_consumer_inventory_wait_phase_of_causal_facts p profile initial a b pre e w constraints
    admitted complete thread snapshot producerSnapshot log tests cta counter clock inLog
      waitId waitClock waitHere difference
  have stage : generationStage site.1=stageIndex counter := by
    apply Fin.ext
    change site.1%2=counter.toNat%2
    rw [tile]
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩
  let record : AsyncIssueRecord:=
    ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
      .mbarrier (objectAddress p (coord p 0) (generationStage site.1))
        (roleTransferBytes site.2.1)⟩
  have issueHere : (w.graph e).asyncIssue? issue=some (point,record) := by
    simp only [ExecutionGraph.asyncIssue?,issueEvent,SourceCopySite.event,sourceCopyIssueAt,point,record]
  have actualPosition:=position
  have actualActive:=active
  rw [stage] at actualPosition actualActive
  exact source_completion_observed_by_matching_wait_of_causal_facts p profile initial a b pre e w constraints
    complete (coord p 0) thread counter issue completion completionIndex waitId waitIndex waitClock
    point record state issueHere rfl own actualPosition actualActive waitPosition waitHere
      (phase.trans (by rw [tile,selected]))


theorem source_thread_successful_wait_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (inventory : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (before : counter.toNat < p.slices.toNat) :
    ∃ clock waitId waitClock waitIndex,
      (counter,clock)∈inventory.log ∧
      (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock) ∧
      waitClock+10=clock ∧
      ExecutionGraph.mbarrierPosition w.mbarriers (stageObject (stageIndex counter)) waitIndex waitId ∧
      w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  have positive : 0 < p.slices.toNat := by have bound:=pre.atLeastTwoSlices;omega
  obtain ⟨clock,inLog⟩:=inventory.counter_present positive counter before
  have control:=SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (inventory.actual _ inLog)
  obtain ⟨waitId,waitClock,waitHere,waitRecord,difference⟩:=
    SourceControlIteration.successful_wait_graph p profile initial e w admitted complete
      thread p.slices (producerFlag p thread) (counter,clock) control
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers waitId
    (successfulAcquireRecord p thread counter) waitRecord
  have expectedLayout : (w.graph e).layout (successfulAcquireRecord p thread counter).address=
      some (stageObject (stageIndex counter)) :=barrier_object_layout p initial thread (stageIndex counter)
  have same:=Option.some.inj (layout.symm.trans expectedLayout)
  subst object
  exact ⟨clock,waitId,waitClock,index,inLog,waitHere,difference,position,
    source_consumer_inventory_wait_phase_of_causal_facts p profile initial a b pre e w constraints admitted complete
      thread snapshot producerSnapshot inventory.log inventory.trace (inventory.cta false)
        counter clock inLog waitId waitClock waitHere difference⟩


theorem source_past_copy_before_wgmma_read_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (siteMember : site∈generationCopySiteLog p (coord p 0) p.slices copies.log)
    (issue effect : Nat)
    (issueHere : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (effectOf : (w.graph e).asyncEffectOf issue effect)
    (hasMemory : ((w.graph e).memory? effect).isSome)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (inLog : (counter,clock)∈source.log)
    (earlier : site.1 ≤ counter.toNat)
    (operation read operationClock : Nat)
    (operationPoint : (w.graph e).programPoint operation=
      some ⟨(geometry p).threadId thread,operationClock,0,0⟩)
    (operationDifference : operationClock+3=clock)
    (readOf : (w.graph e).wgmmaReadOf operation read)
    (byte : PhysicalByte) (address : ByteAddress)
    (writeAccess : (w.graph e).accessesAddress effect address byte)
    (readAccess : (w.graph e).accessesAddress read address byte)
    (writeProxy : (w.graph e).memoryProxy effect .async)
    (sameCTA : (w.graph e).sameCTA effect read) :
    w.cause e byte effect read := by
  have siteBound:=source_copy_site_tile_bound p profile initial a b pre e w copies site siteMember
  let earlierCounter:=BitVec.ofNat 32 site.1
  have word : earlierCounter.toNat=site.1 := by
    change site.1%4294967296=site.1
    apply Nat.mod_eq_of_lt
    have range:=p.slices.isLt
    omega
  obtain ⟨earlierClock,waitId,waitClock,waitIndex,earlierMember,waitHere,difference,waitPosition,selected⟩:=
    source_thread_successful_wait_of_causal_facts p profile initial a b pre e w constraints admitted complete
      producerSnapshot thread snapshot source earlierCounter (by omega)
  obtain ⟨completion,completionIndex,state,own,position,active,phase⟩:=
    source_copy_own_history_of_causal_facts p profile initial a b pre e w constraints admitted complete
      producerSnapshot copies site siteMember issue issueHere
  obtain ⟨observed,inScope⟩:=source_copy_observed_by_consumer_wait_of_causal_facts p profile initial a b pre
    e w constraints admitted complete producerSnapshot copies site siteMember issue completion
      completionIndex state issueHere own position active thread snapshot source.log source.trace
        (source.cta false) earlierCounter earlierClock earlierMember word.symm waitId waitClock waitIndex
          waitHere difference waitPosition
  have acquired:=source_effect_acquiring_completion p profile initial e w thread earlierCounter
    issue effect waitId waitClock effectOf hasMemory observed inScope waitHere
  have ordered:=source_thread_clocks_ordered p profile initial a b pre e admitted complete thread
    source.log (source.cta false)
  have clocks:=source.trace.ordered_member_clocks ordered earlierCounter counter earlierClock clock
    earlierMember inLog (by omega)
  have waitPoint:=(w.graph e).program_point_of_event waitId
    (successfulAcquireEvent p thread earlierCounter waitClock)
      ⟨(geometry p).threadId thread,waitClock,0,0⟩ waitHere rfl
  have before : (w.graph e).po waitId operation :=
    (w.graph e).po_of_instruction_lt _ _ _ _ waitPoint operationPoint rfl (by
      change waitClock < operationClock
      omega)
  exact (w.graph e).bulk_acquired_before_wgmma_read w.barriers w.mbarriers byte
    effect waitId operation read address acquired readOf writeAccess readAccess writeProxy sameCTA
      ((w.graph e).po_into_wgmma_base w.barriers w.mbarriers before)


theorem source_thread_read_completion_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩))
    (emitter : point.thread=(geometry p).threadId thread)
    (difference : point.instruction+3=clock)
    (read : Nat) (readOf : (w.graph e).wgmmaReadOf operation read) :
    ∃ waitId waitPoint,
      (w.graph e).asyncWait? waitId=some (waitPoint,⟨.wgmma,0,.full⟩) ∧
      waitPoint.thread=(geometry p).threadId thread ∧ waitPoint.instruction+1=clock ∧
      (w.graph e).groupCompletionOrder read waitId := by
  have actual:=SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (source.actual _ member)
  obtain ⟨start,entry,snapshot,pc,running,cta⟩:=actual
  have relation:=snapshot.wgmma_cta_clock
  dsimp only [Prod.fst,Prod.snd] at relation cta
  have clockEq : point.instruction=(descriptorPrefix counter snapshot.computed.waited 5).instruction := by omega
  obtain ⟨issue,memory,async,effect,memoryHere,kind,attributes⟩:=readOf
  obtain ⟨commit,waitId,commitHere,waitHere,required⟩:=
    compute_specific_required_wait_at_source_point p profile initial e w constraints.toCausalityProtocolEvidence.orderingEvidence
      admitted complete thread start counter entry snapshot.computed snapshot.computeRun pc running
        operation point n record emitter clockEq issue async found
  let waitPoint : ProgramPoint:=⟨(geometry p).threadId thread,snapshot.computed.issued.instruction+1,1,1⟩
  refine ⟨waitId,waitPoint,waitHere,rfl,?_,?_⟩
  · change (snapshot.computed.issued.instruction+1)+1=clock
    change snapshot.computed.issued.instruction+2=clock at cta
    omega
  · exact ⟨issue,waitPoint,⟨.wgmma,0,.full⟩,memory,required,effect,waitHere,memoryHere,Or.inl rfl⟩


theorem source_wgmma_read_before_future_copy_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w)
    (thread : ThreadCoord (geometry p))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (inLog : (counter,clock)∈source.log)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩))
    (emitter : point.thread=(geometry p).threadId thread)
    (difference : point.instruction+3=clock)
    (read : Nat) (readOf : (w.graph e).wgmmaReadOf operation read)
    (site : SourceCopySite) (siteMember : site∈generationCopySiteLog p (coord p 0) p.slices copies.log)
    (stage : generationStage site.1=stageIndex counter) (later : counter.toNat < site.1)
    (issue effect : Nat)
    (issueHere : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (effectOf : (w.graph e).asyncEffectOf issue effect)
    (hasMemory : ((w.graph e).memory? effect).isSome)
    (byte : PhysicalByte) (address : ByteAddress)
    (readAccess : (w.graph e).accessesAddress read address byte)
    (writeAccess : (w.graph e).accessesAddress effect address byte)
    (readProxy : (w.graph e).memoryProxy read .async)
    (writeProxy : (w.graph e).memoryProxy effect .async)
    (sameCTA : (w.graph e).sameCTA read effect) :
    w.cause e byte read effect := by
  obtain ⟨waitId,waitPoint,waitHere,waitThread,waitClock,completed⟩:=
    source_thread_read_completion_of_causal_facts p profile initial e w constraints admitted complete thread source
      counter clock inLog operation point n record found emitter difference read readOf
  have positive : 0 < p.slices.toNat := by have bound:=pre.atLeastTwoSlices;omega
  have counterBound:=source.trace.member_counter_bound (by simpa using positive) (counter,clock) inLog
  obtain ⟨producerClock,unusedWait,unusedClock,unusedIndex,producerMember,unusedHere,
    unusedDifference,unusedPosition,unusedPhase⟩:=source_producer_wait_of_causal_facts p profile initial a b pre
      e w constraints admitted complete producerSnapshot copies counter counterBound
  have parity:=congrArg Fin.val stage
  change site.1%2=counter.toNat%2 at parity
  have laterTwo : counter.toNat+2 ≤ site.1 := by omega
  obtain ⟨refillCounter,refillClock,refillMember,enabled,tile,issueClock⟩:=
    source_copy_site_refill p (coord p 0) p.slices copies.log site siteMember (by omega)
  have producerOrdered:=source_inventory_clocks_ordered p profile initial a b pre e admitted complete
    copies.log copies.cta
  have producerClocks:=copies.trace.ordered_member_clocks producerOrdered counter refillCounter
    producerClock refillClock producerMember refillMember (by omega)
  have atConsumer:=annotated_cta_source_at_counter p profile initial e thread p.slices source.log
    source.trace (source.cta false) counter clock inLog
  have atProducer:=annotated_cta_source_at_counter p profile initial e (coord p 0) p.slices copies.log
    copies.trace copies.cta counter producerClock producerMember
  obtain ⟨arrival,ret,returnPoint,arrivalHere,returnHere,normalized,barrier⟩:=
    graph_cta_same_source_ordinal_synchronizes p profile initial a b pre e w
      constraints.toCausalityProtocolEvidence.orderingEvidence complete admitted.instructions thread (coord p 0)
        (counter.toNat+1) _ _ _ _ atConsumer atProducer
  have waitPointHere:=(w.graph e).async_wait_program_point waitId waitPoint ⟨.wgmma,0,.full⟩ waitHere
  have arrivalPointHere:=cta_arrival_program_point (w.graph e) arrival
    (sourceCtaPoint p thread clock).1 (sourceCtaPoint p thread clock).2 arrivalHere
  have waitBefore : (w.graph e).po waitId arrival :=
    (w.graph e).po_of_instruction_lt _ _ _ _ waitPointHere arrivalPointHere waitThread (by
      change waitPoint.instruction < clock
      omega)
  obtain ⟨returnEvent,returnEventHere,returnOrigin,returnKind⟩:=
    (w.graph e).return_info ret returnPoint (sourceCtaPoint p (coord p 0) producerClock).2 returnHere
  have returnPointHere:=(w.graph e).program_point_of_event ret returnEvent returnPoint returnEventHere returnOrigin
  have issuePointHere:=(w.graph e).program_point_of_event issue _ _
    issueHere (show (site.event p (coord p 0)).origin=
      .program ⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩ from rfl)
  have returnThread : returnPoint.thread=(geometry p).threadId (coord p 0) :=
    congrArg ProgramPoint.thread normalized
  have returnClock : returnPoint.instruction=producerClock :=
    congrArg ProgramPoint.instruction normalized
  have returnBefore : (w.graph e).po ret issue :=
    (w.graph e).po_of_instruction_lt _ _ _ _ returnPointHere issuePointHere returnThread (by
      change returnPoint.instruction < site.2.2
      omega)
  have groupBase : w.base e read waitId :=
    (w.graph e).copy_aware_base_subset_wgmma_base w.barriers w.mbarriers
      (Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr completed)))))))
  have waitBase : w.base e waitId arrival :=
    (w.graph e).po_into_wgmma_base w.barriers w.mbarriers waitBefore
  have barrierBase : w.base e arrival ret :=
    (w.graph e).copy_aware_base_subset_wgmma_base w.barriers w.mbarriers
      ((w.graph e).ordinary_base_subset_copy_aware_base w.barriers w.mbarriers
        ((w.graph e).sw_into_ordinary_base w.barriers (Or.inr (Or.inl barrier))))
  have returnBase : w.base e ret issue :=
    (w.graph e).po_into_wgmma_base w.barriers w.mbarriers returnBefore
  have data:=source_copy_data_order p profile initial e w site issue effect issueHere effectOf hasMemory
  have dataBase : w.base e issue effect :=
    (w.graph e).copy_aware_base_subset_wgmma_base w.barriers w.mbarriers
      (Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl data))))))
  have before : w.base e read effect :=
    Rel.tc_trans groupBase (Rel.tc_trans waitBase (Rel.tc_trans barrierBase (Rel.tc_trans returnBase dataBase)))
  exact (w.graph e).same_cta_async_base_into_cause w.barriers w.mbarriers byte read effect address
    readAccess writeAccess readProxy writeProxy sameCTA before


theorem source_thread_operation_stage_layout_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (operation : Nat)
    (operationPoint : (w.graph e).programPoint operation=
      some ⟨(geometry p).threadId thread,clock-3,0,0⟩) :
    ∃ actual : WgmmaIssueRecord multiplySpec.n,
      (w.graph e).wgmmaIssue? operation=some
        (⟨(geometry p).threadId thread,clock-3,0,0⟩,⟨multiplySpec.n,actual⟩) ∧
      actual.aStorage=.shared (tileDescriptor (aBufferStart (stageIndex counter))) false ∧
      actual.bDescriptor=tileDescriptor (bBufferStart (stageIndex counter)) ∧
      actual.format=.f16 ∧ actual.transposeB=false := by
  have control:=SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (source.actual _ member)
  obtain ⟨start,entry,snapshot,pc,running,cta⟩:=control
  have relation:=snapshot.wgmma_cta_clock
  dsimp only [Prod.fst,Prod.snd] at relation cta
  have actualClock : (descriptorPrefix counter snapshot.computed.waited 5).instruction=clock-3 := by omega
  obtain ⟨actualOperation,actualHere⟩:=compute_actual_issue_graph p profile initial e w admitted complete
    thread start counter entry snapshot.computed snapshot.computeRun pc running
  have eventHere:=(w.graph e).event_of_wgmma_issue actualOperation
    ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.computed.waited 5).instruction,0,0⟩
      multiplySpec.n (snapshot.computed.data.record (descriptorPrefix counter snapshot.computed.waited 5)) actualHere
  have actualPoint:=(w.graph e).program_point_of_event actualOperation _ _
    eventHere (show (EventOrigin.program
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.computed.waited 5).instruction,0,0⟩)=
        .program ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.computed.waited 5).instruction,0,0⟩ from rfl)
  rw [actualClock] at actualPoint actualHere
  have same:=constraints.programPoints operation actualOperation
    ⟨(geometry p).threadId thread,clock-3,0,0⟩ operationPoint actualPoint
  rw [←same] at actualHere
  obtain ⟨aLayout,bLayout,format,transpose,accumulate⟩:=snapshot.computed.record_layout
  exact ⟨_,actualHere,aLayout,bLayout,format,transpose⟩


theorem graph_shared_wgmma_input_cover_of_causal_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : SourceCausalProofFacts e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (source : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈source.log)
    (operation : Nat) (operationPoint : (w.graph e).programPoint operation=
      some ⟨(geometry p).threadId thread,clock-3,0,0⟩)
    (read : Nat) (readOf : (w.graph e).wgmmaReadOf operation read)
    (event : Event SymbolicByte) (here : (w.graph e).event? read=some event)
    (memoryOp : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? read=some memoryOp) (selected : memoryOp.read=some access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value)
    (allocation : byte.allocation=6) :
    ∃ (role : Fin 2) (element slot : Nat) (readValue : ℝ),
      2*(element+1) ≤ roleTransferBytes role ∧
      (w.graph e).wgmmaInputRead ⟨(geometry p).threadId thread,clock-3,0,0⟩ slot
        ((inputMap p role).sharedByte (BitVec.ofNat 64 (tileOffset (stageIndex counter) role)) element)
          .f16 readValue read := by
  obtain ⟨record,issueHere,aLayout,bLayout,format,transpose⟩:=
    source_thread_operation_stage_layout_of_causal_facts p profile initial e w constraints admitted complete
      thread source counter clock member operation operationPoint
  let point : ProgramPoint:=⟨(geometry p).threadId thread,clock-3,0,0⟩
  obtain ⟨slot,bound,origin⟩:=graph_shared_wgmma_read_slot p profile initial a b pre e w complete
    operation point multiplySpec.n record issueHere read readOf event here memoryOp access found selected
      byte value physical allocation
  let lane:=wgmmaThreadLane ((geometry p).threadId thread)
  by_cases isA : slot < 8
  · let piece : Fin 8:=⟨slot,isA⟩
    obtain ⟨expected,expectedRead⟩:=constraints.wgmma.groups.sharedA operation point multiplySpec.n record
      (tileDescriptor (aBufferStart (stageIndex counter))) false issueHere aLayout piece
    have provenance:=expectedRead
    obtain ⟨expectedEvent,expectedOp,expectedAccess,expectedHere,expectedOrigin,rest⟩:=provenance
    have same:=(graph_source_unique_async_origins p profile initial a b pre e complete w) read expected event expectedEvent point.thread point.instruction 0 slot
      here expectedHere origin expectedOrigin
    have actualRead:=expectedRead
    rw [←same] at actualRead
    let element:=(wgmma64A lane piece).row.val*16+(wgmma64A lane piece).column.val
    have elementBound : 2*(element+1) ≤ roleTransferBytes (0:Fin 2) := by
      have row:=(wgmma64A lane piece).row.isLt
      have column:=(wgmma64A lane piece).column.isLt
      change 2*(element+1) ≤ 2048
      dsimp only [element]
      omega
    have address:=a_operand_tma_address p counter lane piece
    rw [a_buffer_start_bytes] at address
    have addressEq : wgmmaOperandByteAddress (tileDescriptor (aBufferStart (stageIndex counter))) .b16 .k
        (wgmma64A lane piece).row.val (wgmma64A lane piece).column.val=
        (inputMap p (0:Fin 2)).sharedByte (BitVec.ofNat 64 (tileOffset (stageIndex counter) 0)) element := by
      simpa [inputMap,tileOffset,element] using address
    refine ⟨0,element,slot,record.a piece,elementBound,?_⟩
    simpa only [point,lane,format,wgmmaMajorFromTranspose,Bool.false_eq_true,reduceIte,addressEq] using actualRead
  · have slotEq : slot=8 := by omega
    subst slot
    let piece : Fin (multiplySpec.n.val+1):=0
    obtain ⟨expected,expectedRead⟩:=constraints.wgmma.groups.sharedB operation point multiplySpec.n record issueHere piece
    have provenance:=expectedRead
    obtain ⟨expectedEvent,expectedOp,expectedAccess,expectedHere,expectedOrigin,rest⟩:=provenance
    have same:=(graph_source_unique_async_origins p profile initial a b pre e complete w) read expected event expectedEvent point.thread point.instruction 0 8
      here expectedHere origin expectedOrigin
    have actualRead:=expectedRead
    rw [←same] at actualRead
    let element:=(wgmma64B multiplySpec.n lane piece).column.val*16+(wgmma64B multiplySpec.n lane piece).row.val
    have elementBound : 2*(element+1) ≤ roleTransferBytes (1:Fin 2) := by
      have row:=(wgmma64B multiplySpec.n lane piece).row.isLt
      have column:=(wgmma64B multiplySpec.n lane piece).column.isLt
      change 2*(element+1) ≤ 256
      dsimp only [element]
      change (wgmma64B multiplySpec.n lane piece).column.val < 8 at column
      omega
    have address:=b_operand_tma_address p counter lane piece
    rw [b_buffer_start_bytes] at address
    have addressEq : wgmmaOperandByteAddress (tileDescriptor (bBufferStart (stageIndex counter))) .b16 .k
        (wgmma64B multiplySpec.n lane piece).column.val (wgmma64B multiplySpec.n lane piece).row.val=
        (inputMap p (1:Fin 2)).sharedByte (BitVec.ofNat 64 (tileOffset (stageIndex counter) 1)) element := by
      simpa [inputMap,tileOffset,element] using address
    refine ⟨1,element,8,record.b piece,elementBound,?_⟩
    simpa only [point,lane,piece,Fin.val_zero,Nat.add_zero,format,bLayout,transpose,wgmmaMajorFromTranspose,Bool.false_eq_true,
      reduceIte,addressEq] using actualRead


#print axioms source_past_copy_before_wgmma_read_of_causal_facts
#print axioms source_wgmma_read_before_future_copy_of_causal_facts
#print axioms graph_shared_wgmma_input_cover_of_causal_facts
end HopperMatmulParam
