import Kernels.MoEPipeline.HistoryLocalReadProof
import Kernels.MoEExperts.ProducedInputProof
import Kernels.MoEExperts.HistoryProductProof

namespace MoEPipeline
open PTX.Model MoEExperts
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- Actual Experts input/weight loads read the stream's incoming bytes.
The load is located in the raw snapshot;no local Consistent is assumed. -/
theorem actual_history_experts_readonly_scalar_value
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (localInitial : InitialMemory) (e : ObservedExecution (kernel (expertParams cfg) profile localInitial))
    (snapshotFound : trace.snapshots[1]?=some ⟨kernel (expertParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (geometry (expertParams cfg))) (buffer : MoEExperts.Buffer)
    (input : IsReadOnlyInputByte ⟨MoEExperts.allocation buffer,0⟩)
    (i : Fin (elements (expertParams cfg) buffer)) (value expected : ℝ) (id clock : Nat)
    (initialBytes : ∀ j : Fin 4,initial ⟨MoEExperts.allocation buffer,4*i.val+j.val⟩=realBytes .f32 expected j)
    (event : e.events[id]?=some (inputEvent (expertParams cfg) thread clock
      (bufferAccess (expertParams cfg) buffer i (realBytes .f32 value)
        (HistoryTrace.address_buffer_no_wrap (expertParams cfg) (experts_address_facts cfg cfgValid) buffer)))) :
    value=expected := by
  have bounded:=(List.getElem?_eq_some_iff.mp event).1
  let localId : Fin e.events.length:=⟨id,bounded⟩
  apply represented_real_unique .f32 (realBytes .f32 value) value expected (realBytes_represents _ _)
  intro j
  have reading:=HistoryTrace.address_input_event_byte (expertParams cfg) (experts_address_facts cfg cfgValid)
    profile localInitial e w.rf w.co w.sc thread buffer i (realBytes .f32 value) clock id event j
  have region : IsReadOnlyInputByte ⟨MoEExperts.allocation buffer,4*i.val+j.val⟩:=input
  have byte:=actual_history_snapshot_readonly_value cfg profile cfgValid trace complete w checks 1
    ⟨kernel (expertParams cfg) profile localInitial,e⟩ snapshotFound localId
    ⟨MoEExperts.allocation buffer,4*i.val+j.val⟩ region (realBytes .f32 value j) reading
  exact byte.trans (initialBytes j)

theorem actual_history_experts_x_value
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (inputBytes : ∀ r : Fin cfg.arena.n.toNat,∀ k : Fin cfg.arena.d.toNat,∀ j : Fin 4,
      initial ⟨4,4*(r.val*cfg.arena.d.toNat+k.val)+j.val⟩=realBytes .f32 (inputs r k) j)
    (localInitial : InitialMemory) (e : ObservedExecution (kernel (expertParams cfg) profile localInitial))
    (snapshotFound : trace.snapshots[1]?=some ⟨kernel (expertParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (geometry (expertParams cfg)))
    (r : Fin cfg.arena.n.toNat) (k : Fin cfg.arena.d.toNat) (value : ℝ) (id clock : Nat)
    (hi : r.val*cfg.arena.d.toNat+k.val<elements (expertParams cfg) 1)
    (event : e.events[id]?=some (inputEvent (expertParams cfg) thread clock
      (bufferAccess (expertParams cfg) 1 ⟨r.val*cfg.arena.d.toNat+k.val,hi⟩ (realBytes .f32 value)
        (HistoryTrace.address_buffer_no_wrap (expertParams cfg) (experts_address_facts cfg cfgValid) 1)))) :
    value=inputs r k := by
  apply actual_history_experts_readonly_scalar_value cfg profile cfgValid trace complete w checks
    localInitial e snapshotFound thread 1 (Or.inr (Or.inr (Or.inl rfl)))
    ⟨r.val*cfg.arena.d.toNat+k.val,hi⟩ value (inputs r k) id clock
  · exact inputBytes r k
  · exact event

theorem actual_history_experts_weight_value
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (weightBytes : ∀ expert : Fin 2,∀ k : Fin cfg.arena.d.toNat,∀ c : Fin cfg.arena.h.toNat,∀ j : Fin 4,
      initial ⟨5+expert.val,4*(k.val*cfg.arena.h.toNat+c.val)+j.val⟩=realBytes .f32 (weights expert k c) j)
    (localInitial : InitialMemory) (e : ObservedExecution (kernel (expertParams cfg) profile localInitial))
    (snapshotFound : trace.snapshots[1]?=some ⟨kernel (expertParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (geometry (expertParams cfg)))
    (k : Fin cfg.arena.d.toNat) (c : Fin cfg.arena.h.toNat) (value : ℝ) (id clock : Nat)
    (hi : k.val*cfg.arena.h.toNat+c.val<elements (expertParams cfg)
      (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids))
    (event : e.events[id]?=some (inputEvent (expertParams cfg) thread clock
      (bufferAccess (expertParams cfg) (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids)
        ⟨k.val*cfg.arena.h.toNat+c.val,hi⟩ (realBytes .f32 value)
        (HistoryTrace.address_buffer_no_wrap (expertParams cfg) (experts_address_facts cfg cfgValid)
          (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids))))) :
    value=weights (expertIndex (expertParams cfg) thread cfgValid.expertGrids) k c := by
  have region : IsReadOnlyInputByte
      ⟨MoEExperts.allocation (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids),0⟩ := by
    unfold IsReadOnlyInputByte
    rw [MoEExperts.weight_buffer_allocation (expertParams cfg) thread cfgValid.expertGrids]
    have bound:=(expertIndex (expertParams cfg) thread cfgValid.expertGrids).isLt
    dsimp only
    omega
  apply actual_history_experts_readonly_scalar_value cfg profile cfgValid trace complete w checks localInitial e snapshotFound
    thread (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids) region
    ⟨k.val*cfg.arena.h.toNat+c.val,hi⟩ value
    (weights (expertIndex (expertParams cfg) thread cfgValid.expertGrids) k c) id clock
  · intro j
    rw [MoEExperts.weight_buffer_allocation (expertParams cfg) thread cfgValid.expertGrids]
    exact weightBytes (expertIndex (expertParams cfg) thread cfgValid.expertGrids) k c j
  · exact event

#print axioms actual_history_experts_readonly_scalar_value
#print axioms actual_history_experts_x_value
#print axioms actual_history_experts_weight_value
end MoEPipeline
