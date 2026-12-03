import Kernels.MoEExperts.WitnessReadPayloadProof
import Kernels.MoEExperts.AdmissionProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem witness_evidence (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) :
    IndependentWriterWitness.Evidence (witnessObserved p profile initial routes inputs weights pre):=by
  refine
    { complete:=witness_execution_complete p profile initial routes inputs weights pre
      plain:=?_
      ownership:=?_
      points:=witness_program_points_unique p profile initial routes inputs weights pre _ _ _
      noRelease:=?_
      poForward:=witness_po_forward p profile initial routes inputs weights pre _ _ _
      completionForward:=witness_completion_forward p profile initial routes inputs weights pre _ _ _
      singleWriter:=witness_writes_unique p profile initial routes inputs weights pre _ _ _
      payload:=witness_read_payload p profile initial routes inputs weights pre
      writeBeforeRead:=witness_write_before_read p profile initial routes inputs weights pre }
  · intro id event he
    exact (witness_event_basic p profile initial routes inputs weights pre _ _ _ id event he).1
  · intro id event he
    exact (witness_event_basic p profile initial routes inputs weights pre _ _ _ id event he).2.1
  · intro id event he
    exact (witness_event_basic p profile initial routes inputs weights pre _ _ _ id event he).2.2

theorem all_candidate_constraints (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) :
    CandidateConstraints (witnessObserved p profile initial routes inputs weights pre)
      (IndependentWriterWitness.witness (witnessObserved p profile initial routes inputs weights pre)):=
  IndependentWriterWitness.candidate_constraints _ (witness_evidence p profile initial routes inputs weights pre)

theorem joint_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) :
    ∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete:=
  ⟨witnessObserved p profile initial routes inputs weights pre,
    IndependentWriterWitness.consistent _ (witness_evidence p profile initial routes inputs weights pre)
      (kernel_admitted p profile initial routes inputs weights pre),
    witness_execution_complete p profile initial routes inputs weights pre⟩

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) :
    (∀ e : ObservedExecution (kernel p profile initial),Consistent e → e.execution.Complete →
      Post p routes inputs weights e.observe) ∧
    (∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete):=
  ⟨fun e consistent complete=>universal_correctness p profile initial routes inputs weights pre e consistent complete,
    joint_nonvacuity p profile initial routes inputs weights pre⟩

#print axioms witness_evidence
#print axioms all_candidate_constraints
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
#print axioms demo_pre_satisfiable
end MoEExperts
