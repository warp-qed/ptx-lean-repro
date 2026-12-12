import Kernels.AmpereTiledMatmul.NativeWitnessRankedAssemblyFrameProof
import Kernels.AmpereTiledMatmul.NativeWitnessValueAgreementFrameProof
import Kernels.AmpereTiledMatmul.NativeWitnessCausalityLawsFrameProof
import Kernels.AmpereTiledMatmul.NativeWitnessWriteRaceFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
local notation "candidate" => observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger)
include pre extension domain

/-- All eleven original enabled memory fields hold on the same actual
enlarged candidate, including every completion Observer and shared alias. -/
theorem ranked_enabled_memory_laws :
    (rankedGraph p candidate).toByteGraph.EnabledMemoryLaws (rankedGraph p candidate).po
      ((rankedWitness p candidate).cause candidate) := by
  let e:=candidate
  let bytes:=finalByte p profile initial a b pre larger
  refine
    {sources:=ranked_read_source_law p e _ _
     values:=ranked_value_agreement p profile initial a b pre larger extension domain
     coherenceStructure:=ranked_coherence_structure p e
     coherenceComparability:=ranked_coherence_comparability p e _
     coherenceRaces:=actual_ranked_coherence_races p profile initial a b pre larger extension domain bytes
     coherence:=actual_ranked_coherence p profile initial a b pre larger extension domain bytes
     singleCopy:=ranked_single_copy p e _
     rmw:=?_
     scPerLocation:=actual_ranked_sc_per_location p profile initial a b pre larger extension domain bytes
     readBeforeWrite:=actual_ranked_read_before_write p profile initial a b pre larger extension domain bytes
     writeBeforeRead:=actual_ranked_write_before_read p profile initial a b pre larger extension domain bytes}
  have forms : SourceGraphForms (rankedGraph p e):=
    observed_graph_forms p profile initial a b pre larger extension domain bytes
      (rankedRf p e) (rankedCo p e) (fun _ _=>False)
  intro atom write byte other source actual
  exact False.elim (SourceGraphForms.no_rmw (rankedGraph p e) forms atom actual)

theorem actual_candidate_consistent : Consistent candidate :=
  NativeWitness.ranked_consistent_of_enabled p profile initial a b pre larger extension domain
    (ranked_enabled_memory_laws p profile initial a b pre larger extension domain)

/-- Original Pre, full unchanged Consistent, actual Complete and original
matrix-product Post for one and the same constructed expanded execution. -/
theorem original_pre_same_graph_certificate :
    Consistent candidate ∧ (candidate).execution.Complete ∧ Post p a b (candidate).observe := by
  have consistent:=actual_candidate_consistent p profile initial a b pre larger extension domain
  have completed:=observed_complete p profile initial a b pre larger extension domain
    (finalByte p profile initial a b pre larger)
  exact ⟨consistent,completed,NativeFrame.original_pre_correct p profile initial a b pre larger extension candidate consistent completed⟩

/-- Per-original-Pre joint nonvacuity, with no assumed old consistency,
restricted Observer domain, or prescribed expected output. -/
theorem original_pre_joint_nonvacuity :
    ∃ e : ObservedExecution (extendedKernel p profile initial larger),
      Consistent e ∧ e.execution.Complete ∧ Post p a b e.observe :=
  ⟨candidate,original_pre_same_graph_certificate p profile initial a b pre larger extension domain⟩

theorem correctness_and_nonvacuity :
    (∀ e : ObservedExecution (extendedKernel p profile initial larger),
      Consistent e → e.execution.Complete → Post p a b e.observe) ∧
    (∃ e : ObservedExecution (extendedKernel p profile initial larger),Consistent e ∧ e.execution.Complete) := by
  obtain ⟨e,consistent,completed,_⟩:=original_pre_joint_nonvacuity p profile initial a b pre larger extension domain
  exact ⟨NativeFrame.original_pre_correct p profile initial a b pre larger extension,⟨e,consistent,completed⟩⟩

end
#print axioms ranked_enabled_memory_laws
#print axioms actual_candidate_consistent
#print axioms original_pre_same_graph_certificate
#print axioms original_pre_joint_nonvacuity
#print axioms correctness_and_nonvacuity
end AmpereTiledMatmul.NativeWitness
