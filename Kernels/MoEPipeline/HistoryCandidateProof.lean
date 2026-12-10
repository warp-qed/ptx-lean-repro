import Kernels.MoERouting.WitnessLaunchProof
import Kernels.MoEExperts.WitnessLaunchProof
import Kernels.MoECombine.WitnessLaunchProof
import Kernels.MoEPipeline.HistoryWitnessRelationsProof
import Kernels.MoERouting.NonvacuityProof
import Kernels.MoEExperts.NonvacuityProof
import Kernels.MoECombine.NonvacuityProof

namespace MoEPipeline
open PTX.Model
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- A real three-stage candidate for every original initialization. The
existing single-launch evidence is used ONLY to construct this existential
candidate. It is not a filter on raw traces,a new Kernel Pre,or a proof of
the shared CandidateConstraints which still must be assembled separately. -/
theorem actual_history_candidate_with_local_evidence (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initial : InitialMemory) (pre : InitialSpec cfg scores0 scores1 inputs weights initial) :
    ∃ final,∃ trace : SequentialTrace (stages cfg profile) initial final,
      trace.Complete ∧ trace.DirectHandoffs ∧
      (ExecutionContext.stream trace historyMemoryPlan).Admitted ∧
      (∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed) ∧
      (∀ snapshot∈trace.snapshots,∀ id event,
        (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
          event.origin.owningLaunch=snapshot.launch) := by
  classical
  let pre0:=routing_pre cfg profile valid scores0 scores1 inputs weights initial pre
  let e0:=MoERouting.witnessObserved (routingParams cfg) profile ((routing cfg profile).input initial)
    scores0 scores1 pre0
  have facts0 : IndependentWriterWitness.Evidence e0:=
    MoERouting.witness_evidence (routingParams cfg) profile ((routing cfg profile).input initial) scores0 scores1 pre0
  have consistent0 : Consistent e0:=IndependentWriterWitness.consistent e0 facts0
    (MoERouting.kernel_admitted (routingParams cfg) profile ((routing cfg profile).input initial) scores0 scores1 pre0)
  have routed : RoutedSpec cfg scores0 scores1 inputs weights e0.observe:=
    (routing_contract cfg profile valid scores0 scores1 inputs weights).correct initial pre e0 consistent0 facts0.complete
  let pre1:=experts_pre cfg profile valid scores0 scores1 inputs weights e0.observe routed
  let e1:=MoEExperts.witnessObserved (expertParams cfg) profile ((experts cfg profile).input e0.observe)
    (choices cfg scores0 scores1) inputs weights pre1
  have facts1 : IndependentWriterWitness.Evidence e1:=
    MoEExperts.witness_evidence (expertParams cfg) profile ((experts cfg profile).input e0.observe)
      (choices cfg scores0 scores1) inputs weights pre1
  have consistent1 : Consistent e1:=IndependentWriterWitness.consistent e1 facts1
    (MoEExperts.kernel_admitted (expertParams cfg) profile ((experts cfg profile).input e0.observe)
      (choices cfg scores0 scores1) inputs weights pre1)
  have expertPost : ExpertSpec cfg scores0 scores1 inputs weights e1.observe:=
    (experts_contract cfg profile valid scores0 scores1 inputs weights).correct e0.observe routed e1 consistent1 facts1.complete
  let pre2:=combine_pre cfg profile valid scores0 scores1 inputs weights e1.observe expertPost
  let e2:=MoECombine.witnessObserved (combineParams cfg) profile ((combine cfg profile).input e1.observe)
    (expertMatrix cfg scores0 scores1 inputs weights 0) (expertMatrix cfg scores0 scores1 inputs weights 1) pre2
  have facts2 : IndependentWriterWitness.Evidence e2:=
    MoECombine.witness_evidence (combineParams cfg) profile ((combine cfg profile).input e1.observe)
      (expertMatrix cfg scores0 scores1 inputs weights 0) (expertMatrix cfg scores0 scores1 inputs weights 1) pre2
  let trace : SequentialTrace (stages cfg profile) initial e2.observe:=
    .cons e0 (.cons e1 (.cons e2 (.nil e2.observe)))
  have complete : trace.Complete:=⟨facts0.complete,facts1.complete,facts2.complete,trivial⟩
  have handoffs : trace.DirectHandoffs:=⟨rfl,rfl,rfl,trivial⟩
  refine ⟨e2.observe,trace,complete,handoffs,actual_history_admitted cfg profile valid trace handoffs,?_,?_⟩
  · intro snapshot member
    simp only [trace,SequentialTrace.snapshots,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact facts0
    · exact facts1
    · exact facts2
  · intro snapshot member id event found
    simp only [trace,SequentialTrace.snapshots,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact MoERouting.witness_event_launch (routingParams cfg) profile ((routing cfg profile).input initial)
        scores0 scores1 pre0 _ _ _ id event found
    · exact MoEExperts.witness_event_launch (expertParams cfg) profile ((experts cfg profile).input e0.observe)
        (choices cfg scores0 scores1) inputs weights pre1 _ _ _ id event found
    · exact MoECombine.witness_event_launch (combineParams cfg) profile ((combine cfg profile).input e1.observe)
        (expertMatrix cfg scores0 scores1 inputs weights 0) (expertMatrix cfg scores0 scores1 inputs weights 1)
        pre2 _ _ _ id event found

#print axioms actual_history_candidate_with_local_evidence
end MoEPipeline
