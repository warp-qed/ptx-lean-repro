import Kernels.MoEPipeline.StageSpecificationsProof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def routingBuffer : MoERouting.Buffer → Buffer
  | .score0=>0 | .score1=>1 | .route=>2
theorem routing_buffer_injective : Function.Injective routingBuffer:=by
  intro first last same
  cases first <;> cases last <;> simp_all [routingBuffer]
theorem routing_pointer (cfg : Config) (buffer : MoERouting.Buffer) :
    (routingParams cfg).pointer buffer=cfg.arena.pointer (routingBuffer buffer):=by cases buffer <;> rfl
theorem routing_buffer_length (cfg : Config) (buffer : MoERouting.Buffer) :
    cfg.arena.byteLength (routingBuffer buffer)=4*cfg.arena.n.toNat:=by cases buffer <;> rfl

theorem routing_alignment (cfg : Config) (valid : cfg.Valid) (buffer : MoERouting.Buffer)
    (positive : 0<(routingParams cfg).n.toNat) : ((routingParams cfg).pointer buffer).toNat%4=0:=by
  rw [routing_pointer]
  apply valid.arenaValid.aligned
  rw [routing_buffer_length]
  change 0<cfg.arena.n.toNat at positive
  omega
theorem routing_no_wrap (cfg : Config) (valid : cfg.Valid) (buffer : MoERouting.Buffer) :
    ((routingParams cfg).pointer buffer).toNat+4*(routingParams cfg).n.toNat≤2^64:=by
  have bound:=valid.arenaValid.noWrap (routingBuffer buffer)
  rw [routing_buffer_length] at bound
  rw [routing_pointer]
  change (cfg.arena.pointer (routingBuffer buffer)).toNat+4*cfg.arena.n.toNat≤2^64
  exact bound
theorem routing_disjoint (cfg : Config) (valid : cfg.Valid) (first last : MoERouting.Buffer) (different : first≠last) :
    (routingParams cfg).n.toNat=0 ∨
    ((routingParams cfg).pointer first).toNat+4*(routingParams cfg).n.toNat≤((routingParams cfg).pointer last).toNat ∨
    ((routingParams cfg).pointer last).toNat+4*(routingParams cfg).n.toNat≤((routingParams cfg).pointer first).toNat:=by
  have disjoint:=valid.arenaValid.disjoint (routingBuffer first) (routingBuffer last)
    (fun same=>different (routing_buffer_injective same))
  rw [routing_buffer_length,routing_buffer_length] at disjoint
  rw [routing_pointer,routing_pointer]
  rcases disjoint with emptyFirst|emptyLast|before|after
  · exact Or.inl (by change cfg.arena.n.toNat=0;omega)
  · exact Or.inl (by change cfg.arena.n.toNat=0;omega)
  · exact Or.inr (Or.inl before)
  · exact Or.inr (Or.inr after)

theorem routing_pre (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (incoming : InitialMemory) (pre : InitialSpec cfg scores0 scores1 inputs weights incoming) :
    MoERouting.Pre (routingParams cfg) ((routing cfg profile).input incoming) scores0 scores1:=by
  refine
    { geometry:=valid.routingGeometry
      coverage:=valid.routingCoverage
      indexNoWrap:=valid.routingNoWrap
      aligned:=routing_alignment cfg valid
      noWrap:=routing_no_wrap cfg valid
      disjoint:=routing_disjoint cfg valid
      parameters:=routing_input_parameter cfg profile incoming
      input0:=?_
      input1:=?_
      arenaValid:=?_ }
  · intro i byte
    have bound : 4*i.val+byte.val<cfg.arena.byteLength 0:=by
      change 4*i.val+byte.val<4*cfg.arena.n.toNat
      have hi : i.val<cfg.arena.n.toNat:=i.isLt;have hb:=byte.isLt;omega
    have transfer : (routing cfg profile).input incoming ⟨0,4*i.val+byte.val⟩=incoming ⟨0,4*i.val+byte.val⟩:=
      stage_input_buffer_byte (routing cfg profile) cfg.arena valid.arenaValid (routing_global_layout cfg profile) (routing_parameter_allocation cfg profile)
        incoming 0 ⟨4*i.val+byte.val,bound⟩
    exact transfer.trans (pre.score0 i byte)
  · intro i byte
    have bound : 4*i.val+byte.val<cfg.arena.byteLength 1:=by
      change 4*i.val+byte.val<4*cfg.arena.n.toNat
      have hi : i.val<cfg.arena.n.toNat:=i.isLt;have hb:=byte.isLt;omega
    have transfer : (routing cfg profile).input incoming ⟨1,4*i.val+byte.val⟩=incoming ⟨1,4*i.val+byte.val⟩:=
      stage_input_buffer_byte (routing cfg profile) cfg.arena valid.arenaValid (routing_global_layout cfg profile) (routing_parameter_allocation cfg profile)
        incoming 1 ⟨4*i.val+byte.val,bound⟩
    exact transfer.trans (pre.score1 i byte)
  · rw [routing_arena]
    exact valid.arenaValid

#print axioms routing_buffer_injective
#print axioms routing_pointer
#print axioms routing_buffer_length
#print axioms routing_alignment
#print axioms routing_no_wrap
#print axioms routing_disjoint
#print axioms routing_pre
end MoEPipeline
