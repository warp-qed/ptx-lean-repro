import Kernels.MoEPipeline.HistoryWitnessPayloadProof
import Kernels.MoEPipeline.HistoryCandidateProof
import Kernels.MoEPipeline.HistoryCorrectnessProof

namespace MoEPipeline.HistoryWitness
open PTX.Model
variable {cfg : Config} {profile : MachineProfile} {initial final : InitialMemory}
set_option autoImplicit false

/-- All original22 constraints hold on ONE actual shared witness. The
constructive local evidence is discharged by the actual per-Pre candidate
factory,not required of arbitrary raw executions in universal correctness. -/
theorem consistent (valid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (handoffs : trace.DirectHandoffs)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) : Consistent (.stream trace historyMemoryPlan) := by
  have memory:=memory_axioms trace (source_evidence valid trace complete handoffs evidence owners)
    (po_forward valid trace evidence owners) (cause_forward valid trace evidence owners)
  have checks:=constraints_of_memory_and_points trace complete evidence
    (program_points valid trace evidence owners) memory
  exact ⟨actual_history_admitted cfg profile valid trace handoffs,⟨witness trace,checks⟩⟩

#print axioms consistent
end MoEPipeline.HistoryWitness

namespace MoEPipeline
open PTX.Model
set_option autoImplicit false

/-- Per-original-Pre joint nonvacuity of the unified common stream model:
the SAME actual raw trace is both Consistent and Complete. No stronger
mathematical Pre,local-consistency filter or final-value Oracle is added. -/
theorem actual_history_joint_nonvacuity (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initial : InitialMemory) (pre : InitialSpec cfg scores0 scores1 inputs weights initial) :
    ∃ final,∃ trace : SequentialTrace (stages cfg profile) initial final,
      Consistent (.stream trace historyMemoryPlan) ∧ trace.Complete ∧
      FinalSpec cfg scores0 scores1 inputs weights (ExecutionContext.stream trace historyMemoryPlan).observe := by
  obtain ⟨final,trace,complete,handoffs,_,evidence,owners⟩:=
    actual_history_candidate_with_local_evidence cfg profile valid scores0 scores1 inputs weights initial pre
  have consistent:=HistoryWitness.consistent valid trace complete handoffs evidence owners
  exact ⟨final,trace,consistent,complete,
    actual_history_universal_correctness cfg profile valid trace scores0 scores1 inputs weights pre consistent complete⟩

theorem actual_history_correctness_and_nonvacuity (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initial : InitialMemory) (pre : InitialSpec cfg scores0 scores1 inputs weights initial) :
    (∀ final,∀ trace : SequentialTrace (stages cfg profile) initial final,
      Consistent (.stream trace historyMemoryPlan) → trace.Complete →
      FinalSpec cfg scores0 scores1 inputs weights (ExecutionContext.stream trace historyMemoryPlan).observe) ∧
    (∃ final,∃ trace : SequentialTrace (stages cfg profile) initial final,
      Consistent (.stream trace historyMemoryPlan) ∧ trace.Complete ∧
      FinalSpec cfg scores0 scores1 inputs weights (ExecutionContext.stream trace historyMemoryPlan).observe) := by
  constructor
  · intro final trace consistent complete
    exact actual_history_universal_correctness cfg profile valid trace scores0 scores1 inputs weights pre consistent complete
  · exact actual_history_joint_nonvacuity cfg profile valid scores0 scores1 inputs weights initial pre

#print axioms actual_history_joint_nonvacuity
#print axioms actual_history_correctness_and_nonvacuity
end MoEPipeline
