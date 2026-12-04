import Kernels.HopperMatmul.ParameterPrefixValueProof
import Kernels.HopperMatmul.SourceWaitPhaseUniquenessProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Original launch Pre now supplies the actual loaded bounds, conditional
on enabling the SAME witness's guarded memory laws. All source iterations'
successful wait phases follow, including final tiles and arbitrary polling.
The guard remains a separate obligation; this is not matrix correctness. -/
theorem graph_original_pre_source_wait_phases_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (producerSnapshot : RawExecutionSnapshot p profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0))) :
    ∃ log : List SourceIteration,
      SourceIterationTrace p.slices 0 log ∧
      (∀ iteration∈log,SourceControlIteration p profile thread (e.execution.oracle thread)
        p.slices (producerFlag p thread) iteration) ∧
      sourceCtaPoints false (e.execution.finalState thread).events=
        [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
          log.map (fun iteration=>sourceCtaPoint p thread iteration.2) ∧
      ∀ counter clock,(counter,clock)∈log →
        ∀ waitId instruction,
          (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter instruction) →
          instruction+10=clock → w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  have sourceWords:=entry_parameters_of_enabled_witness p profile initial a b pre e admitted complete
    w laws thread snapshot.entry
  have producerWords:=entry_parameters_of_enabled_witness p profile initial a b pre e admitted complete
    w laws (coord p 0) producerSnapshot.entry
  have positive : 2 ≤ producerSnapshot.entry.tripCount.toNat := by
    rw [producerWords.2.2.2]
    exact pre.atLeastTwoSlices
  have range : producerSnapshot.entry.tripCount.toNat ≤ 2^27 := by
    rw [producerWords.2.2.2]
    have bound:=pre.coordinateRange
    unfold inner at bound
    norm_num at bound ⊢
    omega
  obtain ⟨log,tests,actual,cta,phases⟩:=graph_complete_source_wait_phases_universal p profile initial e w
    constraints admitted complete admission thread snapshot producerSnapshot positive range
  rw [sourceWords.2.2.2] at tests actual
  exact ⟨log,tests,actual,cta,phases⟩

#print axioms graph_original_pre_source_wait_phases_of_enabled_laws
end HopperMatmul
