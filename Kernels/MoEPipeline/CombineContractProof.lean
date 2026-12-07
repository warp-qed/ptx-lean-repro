import Kernels.MoEPipeline.ExpertsContractProof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem combine_pre (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (incoming : InitialMemory) (pre : ExpertSpec cfg scores0 scores1 inputs weights incoming) :
    MoECombine.Pre (combineParams cfg) ((combine cfg profile).input incoming)
      (expertMatrix cfg scores0 scores1 inputs weights 0) (expertMatrix cfg scores0 scores1 inputs weights 1):=by
  refine
    { arenaValid:=valid.arenaValid
      sameDevice:=rfl
      geometry:=valid.combineGeometry
      gridZ:=valid.combineGrids
      blockZ:=valid.combineBlock
      rowsCovered:=valid.combineRows
      columnsCovered:=valid.combineColumns
      rowNoWrap:=valid.combineRowNoWrap
      columnNoWrap:=valid.combineColumnNoWrap
      parameters:=combine_input_parameter cfg profile incoming
      first:=?_
      second:=?_ }
  · intro i j byte
    have bound : 4*(i.val*cfg.arena.h.toNat+j.val)+byte.val<cfg.arena.byteLength 6:=by
      simpa [Arena.byteLength,combineParams,Nat.mul_assoc] using matrix_byte_bound i j byte
    have transfer : (combine cfg profile).input incoming ⟨7,4*(i.val*cfg.arena.h.toNat+j.val)+byte.val⟩=
        incoming ⟨7,4*(i.val*cfg.arena.h.toNat+j.val)+byte.val⟩:=
      stage_input_buffer_byte (combine cfg profile) cfg.arena valid.arenaValid (combine_global_layout cfg profile) (combine_parameter_allocation cfg profile)
        incoming 6 ⟨4*(i.val*cfg.arena.h.toNat+j.val)+byte.val,bound⟩
    exact transfer.trans (pre 0 i j byte)
  · intro i j byte
    have bound : 4*(i.val*cfg.arena.h.toNat+j.val)+byte.val<cfg.arena.byteLength 7:=by
      simpa [Arena.byteLength,combineParams,Nat.mul_assoc] using matrix_byte_bound i j byte
    have transfer : (combine cfg profile).input incoming ⟨8,4*(i.val*cfg.arena.h.toNat+j.val)+byte.val⟩=
        incoming ⟨8,4*(i.val*cfg.arena.h.toNat+j.val)+byte.val⟩:=
      stage_input_buffer_byte (combine cfg profile) cfg.arena valid.arenaValid (combine_global_layout cfg profile) (combine_parameter_allocation cfg profile)
        incoming 7 ⟨4*(i.val*cfg.arena.h.toNat+j.val)+byte.val,bound⟩
    exact transfer.trans (pre 1 i j byte)

theorem combine_contract (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) :
    SequentialStageContract (combine cfg profile)
      (ExpertSpec cfg scores0 scores1 inputs weights) (FinalSpec cfg scores0 scores1 inputs weights):=by
  constructor
  · intro incoming pre e consistent complete
    have post:=MoECombine.universal_correctness (combineParams cfg) profile ((combine cfg profile).input incoming)
      (expertMatrix cfg scores0 scores1 inputs weights 0) (expertMatrix cfg scores0 scores1 inputs weights 1)
      (combine_pre cfg profile valid scores0 scores1 inputs weights incoming pre) e consistent complete
    exact combine_post_implies_final cfg scores0 scores1 inputs weights e.observe post
  · intro incoming pre
    exact MoECombine.joint_nonvacuity (combineParams cfg) profile ((combine cfg profile).input incoming)
      (expertMatrix cfg scores0 scores1 inputs weights 0) (expertMatrix cfg scores0 scores1 inputs weights 1)
      (combine_pre cfg profile valid scores0 scores1 inputs weights incoming pre)

#print axioms combine_pre
#print axioms combine_contract
end MoEPipeline
