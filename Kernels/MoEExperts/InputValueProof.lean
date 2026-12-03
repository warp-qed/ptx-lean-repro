import Kernels.MoEExperts.InputAddressProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem weight_buffer_allocation (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) :
    allocation (weightBuffer p thread grids)=5+(expertIndex p thread grids).val:=by
  have bound:=(expert_word_nat p thread grids).2
  have possibilities : thread.block.z.val=0 ∨ thread.block.z.val=1:=by omega
  rcases possibilities with hz|hz <;> simp [allocation,weightBuffer,expertIndex,hz]

theorem consistent_x_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (r : Fin p.arena.n.toNat) (k : Fin p.arena.d.toNat)
    (value : ℝ) (id clock : Nat)
    (hi : r.val*p.arena.d.toNat+k.val<elements p 1)
    (event : e.events[id]?=some (inputEvent p thread clock
      (bufferAccess p 1 ⟨r.val*p.arena.d.toNat+k.val,hi⟩ (realBytes .f32 value)
        (buffer_no_wrap p initial routes inputs weights pre 1)))) :
    value=inputs r k:=by
  apply consistent_scalar_read p profile initial routes inputs weights pre e consistent complete thread 1
    (by decide) (by decide) ⟨r.val*p.arena.d.toNat+k.val,hi⟩ value (inputs r k) clock
  · exact pre.inputs r k
  · intro rf co sc;exact ⟨id,event⟩

theorem consistent_weight_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (k : Fin p.arena.d.toNat) (c : Fin p.arena.h.toNat)
    (value : ℝ) (id clock : Nat)
    (hi : k.val*p.arena.h.toNat+c.val<elements p (weightBuffer p thread pre.expertGrids))
    (event : e.events[id]?=some (inputEvent p thread clock
      (bufferAccess p (weightBuffer p thread pre.expertGrids) ⟨k.val*p.arena.h.toNat+c.val,hi⟩
        (realBytes .f32 value)
        (buffer_no_wrap p initial routes inputs weights pre (weightBuffer p thread pre.expertGrids))))) :
    value=weights (expertIndex p thread pre.expertGrids) k c:=by
  have bound:=(expertIndex p thread pre.expertGrids).isLt
  have notE0 : allocation (weightBuffer p thread pre.expertGrids)≠7:=by
    rw [weight_buffer_allocation];omega
  have notE1 : allocation (weightBuffer p thread pre.expertGrids)≠8:=by
    rw [weight_buffer_allocation];omega
  apply consistent_scalar_read p profile initial routes inputs weights pre e consistent complete thread
    (weightBuffer p thread pre.expertGrids) notE0 notE1 ⟨k.val*p.arena.h.toNat+c.val,hi⟩
    value (weights (expertIndex p thread pre.expertGrids) k c) clock
  · intro byte
    rw [weight_buffer_allocation]
    exact pre.weights (expertIndex p thread pre.expertGrids) k c byte
  · intro rf co sc;exact ⟨id,event⟩

theorem history_event_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final p thread)
    (value : BitVec 32) (route : MemoryAccess SymbolicByte) (history : List IterationData)
    (write : MemoryAccess SymbolicByte) (kind : d.outcome=.selected value route history write)
    (event : Event SymbolicByte) (member : event∈historyEvents p thread 39 history) :
    ∃ id : Nat,e.events[id]?=some event:=by
  have ht : event∈e.execution.threadEvents thread:=by
    change _∈(e.execution.finalState thread).events
    rw [final,final_events p thread d (e.execution.oracle thread) valid]
    simp only [ThreadData.events,kind,List.mem_append]
    tauto
  exact List.mem_iff_getElem?.mp (ScalarMemoryRegime.raw_event_in_observed (kernel p profile initial)
    (graphContext p profile initial) e _ ((e.execution.event_mem _).mpr ⟨thread,ht⟩))

#print axioms weight_buffer_allocation
#print axioms consistent_x_value
#print axioms consistent_weight_value
#print axioms history_event_for_data
end MoEExperts
