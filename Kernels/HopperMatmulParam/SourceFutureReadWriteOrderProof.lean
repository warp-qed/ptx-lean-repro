import Kernels.HopperMatmulParam.SourceReadCompletionProof
import Kernels.HopperMatmulParam.SourceProducerWaitProof
import Kernels.HopperMatmulParam.SharedWriteComparableProof
import Common.Proof.Relations.AsyncSameProxyRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A real WGMMA read completes before an actual later copy can overwrite
its stage. The path is read -> own wait_group -> actual CTA -> producer
issue -> data. No WGMMA issue-to-input or issue-to-complete shortcut is used. -/
theorem source_wgmma_read_before_future_copy
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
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
    source_thread_read_completion p profile initial e w constraints admitted complete thread source
      counter clock inLog operation point n record found emitter difference read readOf
  have positive : 0 < p.slices.toNat := by have bound:=pre.atLeastTwoSlices;omega
  have counterBound:=source.trace.member_counter_bound (by simpa using positive) (counter,clock) inLog
  obtain ⟨producerClock,unusedWait,unusedClock,unusedIndex,producerMember,unusedHere,
    unusedDifference,unusedPosition,unusedPhase⟩:=source_producer_wait p profile initial a b pre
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
      constraints.causalityOrderingEvidence complete admitted.instructions thread (coord p 0)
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

#print axioms source_wgmma_read_before_future_copy
end HopperMatmulParam
