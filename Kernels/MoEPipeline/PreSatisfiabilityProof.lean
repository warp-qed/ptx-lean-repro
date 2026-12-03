import Kernels.MoEPipeline.Proof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- This constructs global test input. The three actual stages initialize
their own private ABI separately through SequentialStage.input. -/
noncomputable def initialFor (cfg : Config) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (other : InitialMemory) : InitialMemory :=
  MoERouting.initialFor (routingParams cfg) scores0 scores1
    (MoEExperts.initialFor (expertParams cfg) (fun _=>0) inputs weights other)

theorem initialFor_spec (cfg : Config) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (other : InitialMemory) : InitialSpec cfg scores0 scores1 inputs weights
      (initialFor cfg scores0 scores1 inputs weights other):=by
  constructor
  · exact MoERouting.initialFor_input0 (routingParams cfg) scores0 scores1
      (MoEExperts.initialFor (expertParams cfg) (fun _=>0) inputs weights other)
  · exact MoERouting.initialFor_input1 (routingParams cfg) scores0 scores1
      (MoEExperts.initialFor (expertParams cfg) (fun _=>0) inputs weights other)
  · intro i k byte
    change MoEExperts.initialFor (expertParams cfg) (fun _=>0) inputs weights other
      ⟨4,4*(i.val*cfg.arena.d.toNat+k.val)+byte.val⟩=_
    exact MoEExperts.initialFor_inputs (expertParams cfg) (fun _=>0) inputs weights other i k byte
  · intro expert k j byte
    fin_cases expert
    · exact MoEExperts.initialFor_weights (expertParams cfg) (fun _=>0) inputs weights other 0 k j byte
    · exact MoEExperts.initialFor_weights (expertParams cfg) (fun _=>0) inputs weights other 1 k j byte

def demoConfig : Config :=
  ⟨⟨0,3,2,2,fun buffer=>BitVec.ofNat 64 (4096*(buffer.val+1))⟩,
    10,11,12,1,4,⟨1,1,2⟩,⟨4,4,1⟩,⟨1,1,1⟩,⟨4,4,1⟩⟩

theorem demo_config_valid : demoConfig.Valid:=by
  constructor
  · constructor
    · intro buffer _;fin_cases buffer <;> decide
    · intro buffer;fin_cases buffer <;> decide
    · intro first last different
      fin_cases first <;> fin_cases last <;> first | exact False.elim (different rfl) | decide
  · decide
  · decide
  · decide
  · simp [demoConfig,routingParams,MoERouting.geometry,LaunchGeometry.structuralValidity]
  · decide
  · decide
  · simp [demoConfig,expertParams,MoEExperts.geometry,LaunchGeometry.structuralValidity]
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · simp [demoConfig,combineParams,MoECombine.geometry,LaunchGeometry.structuralValidity]
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide

theorem demo_pre_satisfiable (scores0 scores1 : Fin demoConfig.arena.n.toNat → ℝ)
    (inputs : Fin demoConfig.arena.n.toNat → Fin demoConfig.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin demoConfig.arena.d.toNat → Fin demoConfig.arena.h.toNat → ℝ) :
    demoConfig.Valid ∧ InitialSpec demoConfig scores0 scores1 inputs weights
      (initialFor demoConfig scores0 scores1 inputs weights (fun _=>.bits 0)):=
  ⟨demo_config_valid,initialFor_spec _ _ _ _ _ _⟩

theorem demo_execution_exists (profile : MachineProfile) (scores0 scores1 : Fin demoConfig.arena.n.toNat → ℝ)
    (inputs : Fin demoConfig.arena.n.toNat → Fin demoConfig.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin demoConfig.arena.d.toNat → Fin demoConfig.arena.h.toNat → ℝ) :
    ∃ final,Nonempty (SequentialExecution (stages demoConfig profile)
      (initialFor demoConfig scores0 scores1 inputs weights (fun _=>.bits 0)) final) ∧
      FinalSpec demoConfig scores0 scores1 inputs weights final:=
  joint_nonvacuity demoConfig profile demo_config_valid scores0 scores1 inputs weights _
    (initialFor_spec _ _ _ _ _ _)

#print axioms initialFor_spec
#print axioms demo_config_valid
#print axioms demo_pre_satisfiable
#print axioms demo_execution_exists
end MoEPipeline
