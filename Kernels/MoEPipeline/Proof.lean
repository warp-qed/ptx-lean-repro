import Kernels.MoEPipeline.CombineContractProof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

noncomputable def stages (cfg : Config) (profile : MachineProfile) : List SequentialStage :=
  [routing cfg profile,experts cfg profile,combine cfg profile]

theorem actual_derivation (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) :
    SequentialDerivation (stages cfg profile)
      (InitialSpec cfg scores0 scores1 inputs weights) (FinalSpec cfg scores0 scores1 inputs weights):=
  .cons (routing_contract cfg profile valid scores0 scores1 inputs weights)
    (.cons (experts_contract cfg profile valid scores0 scores1 inputs weights)
      (.cons (combine_contract cfg profile valid scores0 scores1 inputs weights)
        (.nil (FinalSpec cfg scores0 scores1 inputs weights))))

theorem universal_correctness (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initial final : InitialMemory) (pre : InitialSpec cfg scores0 scores1 inputs weights initial)
    (execution : SequentialExecution (stages cfg profile) initial final) :
    FinalSpec cfg scores0 scores1 inputs weights final:=
  (actual_derivation cfg profile valid scores0 scores1 inputs weights).universal_correctness pre execution

theorem joint_nonvacuity (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initial : InitialMemory) (pre : InitialSpec cfg scores0 scores1 inputs weights initial) :
    ∃ final,Nonempty (SequentialExecution (stages cfg profile) initial final) ∧
      FinalSpec cfg scores0 scores1 inputs weights final:=
  (actual_derivation cfg profile valid scores0 scores1 inputs weights).nonvacuity
    (actual_sequential_plan cfg profile valid) initial pre

theorem correctness_and_nonvacuity (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initial : InitialMemory) (pre : InitialSpec cfg scores0 scores1 inputs weights initial) :
    (∀ final,SequentialExecution (stages cfg profile) initial final →
      FinalSpec cfg scores0 scores1 inputs weights final) ∧
    (∃ final,Nonempty (SequentialExecution (stages cfg profile) initial final) ∧
      FinalSpec cfg scores0 scores1 inputs weights final):=
  (actual_derivation cfg profile valid scores0 scores1 inputs weights).correctness_and_nonvacuity
    (actual_sequential_plan cfg profile valid) initial pre

#print axioms actual_derivation
#print axioms universal_correctness
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
end MoEPipeline
