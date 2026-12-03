import Kernels.MoEPipeline.HandoffRulesProof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

noncomputable def choices (cfg : Config) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ) :
    Fin cfg.arena.n.toNat → Fin 2:=fun i=>MoERouting.selected (scores0 i) (scores1 i)
noncomputable def expertMatrix (cfg : Config) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (expert : Fin 2) : Fin cfg.arena.n.toNat → Fin cfg.arena.h.toNat → ℝ:=fun i j=>
  expertValue cfg.arena.d.toNat cfg.arena.h.toNat (choices cfg scores0 scores1 i) expert (inputs i) weights j
noncomputable def finalMatrix (cfg : Config) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) :
    Fin cfg.arena.n.toNat → Fin cfg.arena.h.toNat → ℝ:=fun i j=>
  dot cfg.arena.d.toNat cfg.arena.h.toNat (inputs i) (weights (choices cfg scores0 scores1 i)) j

structure InitialSpec (cfg : Config) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) (initial : InitialMemory) : Prop where
  score0 : ∀ i : Fin cfg.arena.n.toNat,∀ byte : Fin 4,initial ⟨0,4*i.val+byte.val⟩=realBytes .f32 (scores0 i) byte
  score1 : ∀ i : Fin cfg.arena.n.toNat,∀ byte : Fin 4,initial ⟨1,4*i.val+byte.val⟩=realBytes .f32 (scores1 i) byte
  inputs : ∀ i : Fin cfg.arena.n.toNat,∀ k : Fin cfg.arena.d.toNat,∀ byte : Fin 4,
    initial ⟨4,4*(i.val*cfg.arena.d.toNat+k.val)+byte.val⟩=realBytes .f32 (inputs i k) byte
  weights : ∀ expert : Fin 2,∀ k : Fin cfg.arena.d.toNat,∀ j : Fin cfg.arena.h.toNat,∀ byte : Fin 4,
    initial ⟨5+expert.val,4*(k.val*cfg.arena.h.toNat+j.val)+byte.val⟩=realBytes .f32 (weights expert k j) byte

structure RoutedSpec (cfg : Config) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) (initial : InitialMemory) : Prop where
  routes : ∀ i : Fin cfg.arena.n.toNat,∀ byte : Fin 4,
    initial ⟨2,4*i.val+byte.val⟩=integerBytes 4 (BitVec.ofNat 32 (choices cfg scores0 scores1 i).val) byte
  inputs : ∀ i : Fin cfg.arena.n.toNat,∀ k : Fin cfg.arena.d.toNat,∀ byte : Fin 4,
    initial ⟨4,4*(i.val*cfg.arena.d.toNat+k.val)+byte.val⟩=realBytes .f32 (inputs i k) byte
  weights : ∀ expert : Fin 2,∀ k : Fin cfg.arena.d.toNat,∀ j : Fin cfg.arena.h.toNat,∀ byte : Fin 4,
    initial ⟨5+expert.val,4*(k.val*cfg.arena.h.toNat+j.val)+byte.val⟩=realBytes .f32 (weights expert k j) byte

noncomputable def ExpertSpec (cfg : Config) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) (initial : InitialMemory) : Prop :=
  MoEExperts.Post (expertParams cfg) (choices cfg scores0 scores1) inputs weights initial

noncomputable def FinalSpec (cfg : Config) (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) (initial : InitialMemory) : Prop :=
  ∀ i : Fin cfg.arena.n.toNat,∀ j : Fin cfg.arena.h.toNat,∀ byte : Fin 4,
    initial ⟨9,4*(i.val*cfg.arena.h.toNat+j.val)+byte.val⟩=
      realBytes .f32 (finalMatrix cfg scores0 scores1 inputs weights i j) byte

theorem combine_post_implies_final (cfg : Config)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) (final : InitialMemory)
    (post : MoECombine.Post (combineParams cfg)
      (expertMatrix cfg scores0 scores1 inputs weights 0) (expertMatrix cfg scores0 scores1 inputs weights 1) final) :
    FinalSpec cfg scores0 scores1 inputs weights final:=by
  intro i j byte
  have result:=post i j byte
  have sum : expertMatrix cfg scores0 scores1 inputs weights 0 i j+
      expertMatrix cfg scores0 scores1 inputs weights 1 i j=
      finalMatrix cfg scores0 scores1 inputs weights i j:=
    combine_selected_linear cfg.arena.d.toNat cfg.arena.h.toNat (choices cfg scores0 scores1 i) (inputs i) weights j
  rw [sum] at result
  exact result

#print axioms combine_post_implies_final
end MoEPipeline
