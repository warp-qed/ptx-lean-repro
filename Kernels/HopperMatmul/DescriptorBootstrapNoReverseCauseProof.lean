import Common.PTX.CausalityOrderingEvidence
import Kernels.HopperMatmul.DescriptorBootstrapEarlyClosureProof
import Kernels.HopperMatmul.DescriptorBootstrapNoForwardCauseProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The SAME first read cannot return by the original full BC to the actual
A1 issue17:every backwards primitive preserves earlyclock<19,but that read
is at31. The issue clock is retained actual evaluator evidence,not a Pre. -/
theorem A1CompletionEvidence.no_reverse_base_from_first_read
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (read : FirstReadCompletion e w loop)
    (copy : A1CompletionEvidence e w) (clock : copy.state.instruction=17)
    (constraints : CausalityOrderingEvidence e w) :
    ¬(w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers read.id copy.issue:=by
  intro path
  have pointHere:=(w.graph e).async_issue_program_point copy.issue _ _ copy.issueHere
  have earlyIssue : Early (w.graph e) copy.issue:=by
    apply (early_program_point_iff (w.graph e) copy.issue _ pointHere).mpr
    change copy.state.instruction<19
    rw [clock]
    decide
  have earlyRead:=investigation_base_preserves_early profile initial a b pre answers two tail e same w constraints
    read.id copy.issue path earlyIssue
  have impossible:=(early_at_event (w.graph e) read.id _ read.here).mp earlyRead
  change (31:Nat)<19 at impossible
  omega

/-- Both original byte-cause directions are excluded for ONE actual pair.
This remains conditional on the original CandidateConstraints,whose common
witness is not constructed here. It is not yet an accepted counterexample. -/
theorem A1CompletionEvidence.pair_without_either_byte_cause
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (read : FirstReadCompletion e w loop)
    (copy : A1CompletionEvidence e w) (clock : copy.state.instruction=17)
    (constraints : CausalityOrderingEvidence e w) (admitted : KernelAdmitted (kernel params profile initial)) :
    ∃ pair : AccessPair (w.graph e),pair.readId=read.id ∧
      (w.graph e).asyncEffectOf copy.issue pair.writeId ∧
      ¬(w.graph e).wgmmaAwareCause w.barriers w.mbarriers ⟨6,4098⟩ pair.writeId pair.readId ∧
      ¬(w.graph e).wgmmaAwareCause w.barriers w.mbarriers ⟨6,4098⟩ pair.readId pair.writeId:=by
  obtain ⟨pair,readId,owned,forward,reverse⟩:=copy.pair_without_forward_cause profile initial a b pre answers two tail
    e same w loop read constraints admitted
  refine ⟨pair,readId,owned,forward,?_⟩
  intro cause
  have path:=reverse cause
  rw [readId] at path
  exact copy.no_reverse_base_from_first_read profile initial a b pre answers two tail e same w loop read clock constraints path

/-- Actual copyclock17 is selected from the SAME evaluator construction;
no clock assumption is added to the kernel contract. -/
theorem investigation_pair_without_either_byte_cause
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (read : FirstReadCompletion e w loop)
    (constraints : CausalityOrderingEvidence e w) (admitted : KernelAdmitted (kernel params profile initial)) :
    ∃ pair : AccessPair (w.graph e),
      ¬(w.graph e).wgmmaAwareCause w.barriers w.mbarriers ⟨6,4098⟩ pair.writeId pair.readId ∧
      ¬(w.graph e).wgmmaAwareCause w.barriers w.mbarriers ⟨6,4098⟩ pair.readId pair.writeId:=by
  obtain ⟨copy,clock⟩:=investigation_A1_completion_with_clock profile initial a b pre answers tail e same w
  obtain ⟨pair,readId,owned,forward,reverse⟩:=copy.pair_without_either_byte_cause profile initial a b pre answers two tail
    e same w loop read clock constraints admitted
  exact ⟨pair,forward,reverse⟩

/-- The guard fails using only theseven original causal protocols and original WgmmaGroupRules.
No memory-axiom field is assumed. This is still conditional evidence:the
actual common protocol witness and remaining acceptance fields must be built.
It can now be used to construct the memory field without circularity. -/
theorem investigation_conditional_noMixed_failure
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (read : FirstReadCompletion e w loop)
    (constraints : CausalityOrderingEvidence e w) (admitted : KernelAdmitted (kernel params profile initial)) :
    ¬(w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e):=by
  obtain ⟨pair,forward,reverse⟩:=investigation_pair_without_either_byte_cause profile initial a b pre answers two tail
    e same w loop read constraints admitted
  intro noMixed
  rcases pair.noMixed_requires_cause rfl (w.cause e) noMixed with first | last
  · exact forward first
  · exact reverse last

/-- No caller-supplied read/completion snapshot and no memory law are
needed:both are derived from the actual candidate plus seven original causal protocols and original WgmmaGroupRules.
This remains an implication,not existence of a joint protocol witness. -/
theorem investigation_noMixed_failure_without_memory
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (protocols : CausalityOrderingEvidence e w) (admitted : KernelAdmitted (kernel params profile initial)) :
    ¬(w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e):=by
  obtain ⟨loop⟩:=observed_read_loop_exists profile initial a b pre answers two tail e same
  obtain ⟨read⟩:=loop.first_read_completion w protocols admitted
  exact investigation_conditional_noMixed_failure profile initial a b pre answers two tail e same w loop read protocols admitted

/-- Construct the ORIGINAL memory field after proving its actual global
guard false. These ordering premises contain no memory-axiom field;final full
acceptance still requires all remaining original fields on this SAME graph. -/
theorem investigation_memory_axioms_from_protocols
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (protocols : CausalityOrderingEvidence e w) (admitted : KernelAdmitted (kernel params profile initial)) :
    (w.graph e).toByteGraph.MemoryAxioms (w.graph e).po (w.cause e):=by
  intro noMixed
  exact False.elim (investigation_noMixed_failure_without_memory profile initial a b pre answers two tail e same w protocols admitted noMixed)

#print axioms investigation_noMixed_failure_without_memory
#print axioms investigation_memory_axioms_from_protocols

#print axioms A1CompletionEvidence.no_reverse_base_from_first_read
#print axioms A1CompletionEvidence.pair_without_either_byte_cause
#print axioms investigation_pair_without_either_byte_cause
#print axioms investigation_conditional_noMixed_failure
end HopperMatmul.DescriptorBootstrap
