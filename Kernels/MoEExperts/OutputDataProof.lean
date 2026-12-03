import Kernels.MoEExperts.OutputThreadProof
import Kernels.MoEExperts.OutputWriteDataProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def canonicalOutputClock (p : Params) (routes : Fin p.arena.n.toNat → Fin 2)
    (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) (hr : row p thread<p.arena.n.toNat) : Nat :=
  if routes ⟨row p thread,hr⟩=expertIndex p thread grids then 46+9*p.arena.d.toNat else 37

theorem data_output_clock (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final p thread)
    (active : d.hasOutput) (hr : row p thread<p.arena.n.toNat) :
    d.outputClock=canonicalOutputClock p routes thread pre.expertGrids hr:=by
  have facts:=valid.2
  cases kind : d.outcome with
  | rowInactive=>simp [ThreadData.hasOutput,kind] at active
  | colInactive=>simp [ThreadData.hasOutput,kind] at active
  | unselected value route write=>
    obtain ⟨hr',actual⟩:=consistent_route_value p profile initial routes inputs weights pre e consistent complete
      thread d valid final value route (Or.inl ⟨write,kind⟩)
    rw [kind] at facts
    have different:=facts.2.2.1
    rw [actual,route_different_choice p thread pre.expertGrids] at different
    have mismatch : routes ⟨row p thread,hr⟩≠expertIndex p thread pre.expertGrids:=of_decide_eq_true different
    simp [ThreadData.outputClock,kind,canonicalOutputClock,mismatch]
  | selected value route history write=>
    obtain ⟨hr',actual⟩:=consistent_route_value p profile initial routes inputs weights pre e consistent complete
      thread d valid final value route (Or.inr ⟨history,write,kind⟩)
    rw [kind] at facts
    have selected:=facts.2.2.1
    rw [actual,route_different_choice p thread pre.expertGrids] at selected
    have same : routes ⟨row p thread,hr⟩=expertIndex p thread pre.expertGrids:=
      not_ne_iff.mp (of_decide_eq_false selected)
    simp [ThreadData.outputClock,kind,canonicalOutputClock,same,facts.2.2.2.2.1]

theorem consistent_active_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    ∃ d : ThreadData,d.valid p thread (e.execution.oracle thread) ∧ d.hasOutput ∧
      e.execution.finalState thread=d.final p thread:=by
  obtain ⟨d,valid,answers,final⟩:=consistent_thread_data p profile initial routes inputs weights pre e consistent complete thread
  cases kind : d.outcome with
  | rowInactive=>
    have inactive:=valid.2
    rw [kind] at inactive
    change decide (p.arena.n.toNat≤(rowWord p thread).toNat)=true at inactive
    have le:=of_decide_eq_true inactive
    have word : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread pre.rowNoWrap
    omega
  | colInactive=>
    have inactive:=valid.2
    rw [kind] at inactive
    change _ ∧ decide (p.arena.h.toNat≤(colWord p thread).toNat)=true at inactive
    have le:=of_decide_eq_true inactive.2
    have word : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread pre.columnNoWrap
    omega
  | unselected value route write=>exact ⟨d,valid,by simp [ThreadData.hasOutput,kind],final⟩
  | selected value route history write=>exact ⟨d,valid,by simp [ThreadData.hasOutput,kind],final⟩

theorem data_output_access (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData) (O : Oracle)
    (valid : d.valid p thread O) (active : d.hasOutput) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
        ⟨4,by decide,realBytes .f32 d.outputValue⟩ 4=.ok access ∧
      outputEvent p thread d.outputClock access∈d.events p thread:=by
  have facts:=valid.2
  cases kind : d.outcome with
  | rowInactive=>simp [ThreadData.hasOutput,kind] at active
  | colInactive=>simp [ThreadData.hasOutput,kind] at active
  | unselected value route write=>
    rw [kind] at facts
    refine ⟨write,?_,?_⟩
    · have payload : d.outputValue=0:=by simp [ThreadData.outputValue,kind]
      rw [payload]
      exact facts.2.2.2.2
    · simp [ThreadData.events,ThreadData.outputClock,kind]
  | selected value route history write=>
    rw [kind] at facts
    refine ⟨write,?_,?_⟩
    · have payload : d.outputValue=historyAccumulator history:=by simp [ThreadData.outputValue,kind]
      rw [payload]
      exact facts.2.2.2.2.2.2
    · simp [ThreadData.events,ThreadData.outputClock,kind]

theorem output_buffer_allocation (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) :
    allocation (outputBuffer p thread grids)=7+(expertIndex p thread grids).val:=by
  have bound:=(expert_word_nat p thread grids).2
  have possibilities : thread.block.z.val=0 ∨ thread.block.z.val=1:=by omega
  rcases possibilities with hz|hz <;> simp [allocation,outputBuffer,expertIndex,hz]

#print axioms data_output_clock
#print axioms consistent_active_data
#print axioms data_output_access
#print axioms output_buffer_allocation
end MoEExperts
