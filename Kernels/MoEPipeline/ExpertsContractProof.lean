import Kernels.MoEPipeline.RoutingContractProof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem experts_pre (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (incoming : InitialMemory) (pre : RoutedSpec cfg scores0 scores1 inputs weights incoming) :
    MoEExperts.Pre (expertParams cfg) ((experts cfg profile).input incoming)
      (choices cfg scores0 scores1) inputs weights:=by
  refine
    { arenaValid:=valid.arenaValid
      sameDevice:=rfl
      geometry:=valid.expertGeometry
      expertGrids:=valid.expertGrids
      expertBlock:=valid.expertBlock
      rowsCovered:=valid.expertRows
      columnsCovered:=valid.expertColumns
      rowNoWrap:=valid.expertRowNoWrap
      columnNoWrap:=valid.expertColumnNoWrap
      parameters:=experts_input_parameter cfg profile incoming
      routes:=?_
      inputs:=?_
      weights:=?_ }
  · intro i byte
    have bound : 4*i.val+byte.val<cfg.arena.byteLength 2:=by
      change 4*i.val+byte.val<4*cfg.arena.n.toNat
      have hi : i.val<cfg.arena.n.toNat:=i.isLt;have hb:=byte.isLt;omega
    have transfer : (experts cfg profile).input incoming ⟨2,4*i.val+byte.val⟩=incoming ⟨2,4*i.val+byte.val⟩:=
      stage_input_buffer_byte (experts cfg profile) cfg.arena valid.arenaValid (experts_global_layout cfg profile) (experts_parameter_allocation cfg profile)
        incoming 2 ⟨4*i.val+byte.val,bound⟩
    exact transfer.trans (pre.routes i byte)
  · intro i k byte
    have bound : 4*(i.val*cfg.arena.d.toNat+k.val)+byte.val<cfg.arena.byteLength 3:=by
      simpa [Arena.byteLength,expertParams,Nat.mul_assoc] using matrix_byte_bound i k byte
    have transfer : (experts cfg profile).input incoming ⟨4,4*(i.val*cfg.arena.d.toNat+k.val)+byte.val⟩=
        incoming ⟨4,4*(i.val*cfg.arena.d.toNat+k.val)+byte.val⟩:=
      stage_input_buffer_byte (experts cfg profile) cfg.arena valid.arenaValid (experts_global_layout cfg profile) (experts_parameter_allocation cfg profile)
        incoming 3 ⟨4*(i.val*cfg.arena.d.toNat+k.val)+byte.val,bound⟩
    exact transfer.trans (pre.inputs i k byte)
  · intro expert k j byte
    have bound : 4*(k.val*cfg.arena.h.toNat+j.val)+byte.val<cfg.arena.byteLength (weightBuffer expert):=by
      rw [weight_buffer_length]
      exact matrix_byte_bound k j byte
    have transfer:=stage_input_buffer_byte (experts cfg profile) cfg.arena valid.arenaValid (experts_global_layout cfg profile) (experts_parameter_allocation cfg profile)
      incoming (weightBuffer expert) ⟨4*(k.val*cfg.arena.h.toNat+j.val)+byte.val,bound⟩
    rw [weight_buffer_allocation] at transfer
    exact transfer.trans (pre.weights expert k j byte)

theorem experts_contract (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) :
    SequentialStageContract (experts cfg profile)
      (RoutedSpec cfg scores0 scores1 inputs weights) (ExpertSpec cfg scores0 scores1 inputs weights):=by
  constructor
  · intro incoming pre e consistent complete
    exact MoEExperts.universal_correctness (expertParams cfg) profile ((experts cfg profile).input incoming)
      (choices cfg scores0 scores1) inputs weights (experts_pre cfg profile valid scores0 scores1 inputs weights incoming pre)
      e consistent complete
  · intro incoming pre
    exact MoEExperts.joint_nonvacuity (expertParams cfg) profile ((experts cfg profile).input incoming)
      (choices cfg scores0 scores1) inputs weights (experts_pre cfg profile valid scores0 scores1 inputs weights incoming pre)

#print axioms experts_pre
#print axioms experts_contract
end MoEPipeline
