import Kernels.HopperMatmulParam.WaitPhaseUpperBoundProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- An enabled producer refill, actual source synchronization and bounded loaded T
force this consumer wait not to skip ahead of its own tile phase. This is
one inequality; final two tiles, the lower bound and host binding remain. -/
theorem graph_annotated_refilled_wait_phase_upper_bound
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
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
    graph_annotated_wait_before_refill_arrival p profile initial matrixA matrixB pre e w constraints admitted complete admission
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
  obtain ⟨objectStage,state,activeState,phase⟩:=graph_joint_source_refill_arrival_phase
    p profile initial matrixA matrixB pre e w constraints complete admission tripB logB testsB positiveB rangeB sourceArrivalsB
      counter clockB memberB active refill refillObject refillIndex refillPosition refillHere
  have upper:=graph_successful_wait_before_active_phase p profile initial matrixA matrixB pre e w constraints complete
    refillObject waitIndex refillIndex waitId refill (successfulAcquireRecord p first counter)
      ⟨.primary,.parity (phaseWord counter),true,none⟩ state waitPosition refillPosition waitRecord
      rfl rfl rfl activeState before
  refine ⟨waitId,waitClock,refill,waitHere,difference,refillHere,before,?_⟩
  rw [phase] at upper
  omega

#print axioms graph_annotated_refilled_wait_phase_upper_bound
end HopperMatmulParam
