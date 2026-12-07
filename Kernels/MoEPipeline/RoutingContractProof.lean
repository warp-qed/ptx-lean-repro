import Kernels.MoEPipeline.RoutingPreProof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem matrix_byte_bound {rows cols : Nat} (i : Fin rows) (j : Fin cols) (byte : Fin 4) :
    4*(i.val*cols+j.val)+byte.val<4*(rows*cols):=by
  have cell:=MoEExperts.matrix_cell_lt i.isLt j.isLt
  have bound:=byte.isLt
  omega

def weightBuffer (expert : Fin 2) : Buffer:=⟨4+expert.val,by have bound:=expert.isLt;omega⟩
theorem weight_buffer_allocation (expert : Fin 2) : allocation (weightBuffer expert)=5+expert.val:=by
  fin_cases expert <;> rfl
theorem weight_buffer_length (cfg : Config) (expert : Fin 2) :
    cfg.arena.byteLength (weightBuffer expert)=4*(cfg.arena.d.toNat*cfg.arena.h.toNat):=by
  fin_cases expert <;> simp [weightBuffer,Arena.byteLength,Nat.mul_assoc]

theorem routing_frame_buffer (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (incoming : InitialMemory) (pre : InitialSpec cfg scores0 scores1 inputs weights incoming)
    (e : ObservedExecution ((routing cfg profile).launch incoming)) (consistent : Consistent e)
    (complete : e.execution.Complete) (buffer : Buffer) (notRoute : allocation buffer≠2)
    (delta : Fin (cfg.arena.byteLength buffer)) :
    e.observe ⟨allocation buffer,delta.val⟩=incoming ⟨allocation buffer,delta.val⟩:=by
  have admittedPre:=routing_pre cfg profile valid scores0 scores1 inputs weights incoming pre
  have resolved:=stage_buffer_resolved (routing cfg profile) cfg.arena valid.arenaValid
    (routing_global_layout cfg profile) buffer delta
  have preserved:=MoERouting.unmodified_global_bytes (routingParams cfg) profile ((routing cfg profile).input incoming)
    scores0 scores1 admittedPre e consistent complete cfg.arena.device
    (BitVec.ofNat 64 ((cfg.arena.pointer buffer).toNat+delta.val)) ⟨allocation buffer,delta.val⟩ resolved notRoute
  exact preserved.trans (stage_input_buffer_byte (routing cfg profile) cfg.arena valid.arenaValid
    (routing_global_layout cfg profile) (routing_parameter_allocation cfg profile) incoming buffer delta)

theorem routing_contract (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ) :
    SequentialStageContract (routing cfg profile)
      (InitialSpec cfg scores0 scores1 inputs weights) (RoutedSpec cfg scores0 scores1 inputs weights):=by
  constructor
  · intro incoming pre e consistent complete
    have admittedPre:=routing_pre cfg profile valid scores0 scores1 inputs weights incoming pre
    have post:=MoERouting.universal_correctness (routingParams cfg) profile ((routing cfg profile).input incoming)
      scores0 scores1 admittedPre e consistent complete
    constructor
    · exact post
    · intro i k byte
      have bound : 4*(i.val*cfg.arena.d.toNat+k.val)+byte.val<cfg.arena.byteLength 3:=by
        simpa [Arena.byteLength,Nat.mul_assoc] using matrix_byte_bound i k byte
      have preserved:=routing_frame_buffer cfg profile valid scores0 scores1 inputs weights incoming pre e consistent complete
        3 (by decide) ⟨4*(i.val*cfg.arena.d.toNat+k.val)+byte.val,bound⟩
      exact preserved.trans (pre.inputs i k byte)
    · intro expert k j byte
      have bound : 4*(k.val*cfg.arena.h.toNat+j.val)+byte.val<cfg.arena.byteLength (weightBuffer expert):=by
        rw [weight_buffer_length]
        exact matrix_byte_bound k j byte
      have notRoute : allocation (weightBuffer expert)≠2:=by
        rw [weight_buffer_allocation];have eBound:=expert.isLt;omega
      have preserved:=routing_frame_buffer cfg profile valid scores0 scores1 inputs weights incoming pre e consistent complete
        (weightBuffer expert) notRoute ⟨4*(k.val*cfg.arena.h.toNat+j.val)+byte.val,bound⟩
      rw [weight_buffer_allocation] at preserved
      exact preserved.trans (pre.weights expert k j byte)
  · intro incoming pre
    exact MoERouting.joint_nonvacuity (routingParams cfg) profile ((routing cfg profile).input incoming) scores0 scores1
      (routing_pre cfg profile valid scores0 scores1 inputs weights incoming pre)

#print axioms matrix_byte_bound
#print axioms weight_buffer_allocation
#print axioms weight_buffer_length
#print axioms routing_frame_buffer
#print axioms routing_contract
end MoEPipeline
