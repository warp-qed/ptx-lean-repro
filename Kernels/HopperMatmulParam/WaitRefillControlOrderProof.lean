import Kernels.HopperMatmulParam.SourceControlGraphProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- From exact actual source annotations, a successful wait in iteration g
is base-causally before the producer refill arrive for tile g+2, through the
same iteration's original full-CTA synchronization. This is a control-order
result; no TMA data-to-control shortcut or desired wait phase is assumed. -/
theorem graph_annotated_wait_before_refill_arrival
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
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

#print axioms graph_annotated_wait_before_refill_arrival
end HopperMatmulParam
