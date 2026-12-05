import Kernels.AmpereTiledMatmul.WitnessObserverValueProof
import Kernels.AmpereTiledMatmul.CorrectnessProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- All eleven ORIGINAL enabled memory fields on one actual ranked graph.
No global mixed-size guard, instruction or protocol is removed. -/
theorem ranked_enabled_memory_laws (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    let e:=observed p profile initial a b pre
    (rankedGraph p e).toByteGraph.EnabledMemoryLaws (rankedGraph p e).po ((rankedWitness p e).cause e) := by
  dsimp only
  let e:=observed p profile initial a b pre
  exact
    {sources:=ranked_read_source_law p e _ _
     values:=ranked_value_agreement p profile initial a b pre
     coherenceStructure:=ranked_coherence_structure p e
     coherenceComparability:=ranked_coherence_comparability p e _
     coherenceRaces:=ranked_coherence_races p profile initial a b pre
     coherence:=ranked_coherence p profile initial a b pre
     singleCopy:=ranked_single_copy p e _
     rmw:=ranked_rmw_atomicity p profile initial a b pre
     scPerLocation:=ranked_sc_per_location p profile initial a b pre
     readBeforeWrite:=ranked_read_before_write p profile initial a b pre
     writeBeforeRead:=ranked_write_before_read p profile initial a b pre}

/-- SAME actual complete execution satisfies the unchanged 22-field
component assembly and the unified common Consistent.
Semantic correspondence review remains distinct from theorem checking. -/
theorem actual_candidate_consistent (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    Consistent (observed p profile initial a b pre) :=
  ranked_consistent_of_enabled p profile initial a b pre
    (ranked_enabled_memory_laws p profile initial a b pre)

theorem original_pre_same_graph_certificate (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    let e:=observed p profile initial a b pre
    Consistent e ∧ e.execution.Complete ∧ Post p a b e.observe := by
  dsimp only
  have consistent:=actual_candidate_consistent p profile initial a b pre
  have complete:=observed_complete p profile initial a b pre
  exact ⟨consistent,complete,original_pre_correct p profile initial a b pre _ consistent complete⟩

theorem original_pre_joint_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    ∃ e : ObservedExecution (kernel p profile initial),
      Consistent e ∧ e.execution.Complete ∧ Post p a b e.observe :=
  ⟨observed p profile initial a b pre,original_pre_same_graph_certificate p profile initial a b pre⟩

theorem demo_pre_and_joint_nonvacuity (profile : MachineProfile)
    (a : Matrix 32 32) (b : Matrix 32 16) :
    ∃ (initial : InitialMemory) (e : ObservedExecution (kernel demoParams profile initial)),
      Pre demoParams initial a b ∧ Consistent e ∧ e.execution.Complete ∧ Post demoParams a b e.observe := by
  obtain ⟨initial,pre⟩:=pre_satisfiable a b
  obtain ⟨e,consistent,complete,post⟩:=original_pre_joint_nonvacuity demoParams profile initial a b pre
  exact ⟨initial,e,pre,consistent,complete,post⟩

#print axioms ranked_enabled_memory_laws
#print axioms actual_candidate_consistent
#print axioms original_pre_same_graph_certificate
#print axioms original_pre_joint_nonvacuity
#print axioms demo_pre_and_joint_nonvacuity
end AmpereTiledMatmul.Witness
