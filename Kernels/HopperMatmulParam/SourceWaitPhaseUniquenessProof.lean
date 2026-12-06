import Kernels.HopperMatmulParam.CompleteSourceWaitPhaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The phase result does not depend on which graph lookup chose the real
successful wait: all actual events at the same source-success position are
identical by the original uniqueProgramPoints rule. -/
theorem graph_complete_source_wait_phases_universal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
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
  obtain ⟨log,tests,actual,cta,phases⟩:=graph_complete_source_wait_phases p profile initial matrixA matrixB pre e w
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

#print axioms graph_complete_source_wait_phases_universal
end HopperMatmulParam
