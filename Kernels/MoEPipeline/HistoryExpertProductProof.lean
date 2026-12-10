import Kernels.MoEPipeline.HistoryExpertInputValueProof
import Kernels.MoEExperts.ProducedInputProof
import Kernels.MoEExperts.HistoryProductProof

namespace MoEPipeline
open PTX.Model MoEExperts
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- The actual loop's accumulated value follows from its actual load
events constrained by the common witness and the original incoming data. -/
theorem actual_history_experts_history_product
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (inputBytes : ∀ r : Fin cfg.arena.n.toNat,∀ k : Fin cfg.arena.d.toNat,∀ j : Fin 4,
      initial ⟨4,4*(r.val*cfg.arena.d.toNat+k.val)+j.val⟩=realBytes .f32 (inputs r k) j)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (weightBytes : ∀ expert : Fin 2,∀ k : Fin cfg.arena.d.toNat,∀ c : Fin cfg.arena.h.toNat,∀ j : Fin 4,
      initial ⟨5+expert.val,4*(k.val*cfg.arena.h.toNat+c.val)+j.val⟩=realBytes .f32 (weights expert k c) j)
    (localInitial : InitialMemory) (e : ObservedExecution (kernel (expertParams cfg) profile localInitial))
    (snapshotFound : trace.snapshots[1]?=some ⟨kernel (expertParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (geometry (expertParams cfg))) (entry : MachineState)
    (hr : row (expertParams cfg) thread<(expertParams cfg).arena.n.toNat) (hc : col (expertParams cfg) thread<(expertParams cfg).arena.h.toNat)
    (history : List IterationData)
    (valid : HistoryValid (expertParams cfg) thread (e.execution.oracle thread) entry (expertParams cfg).arena.d
      ((expertParams cfg).arena.pointer 3+xRowBytes (expertParams cfg) thread)
      (selectedWeight (expertParams cfg) thread+columnBytes (expertParams cfg) thread) (strideBytes (expertParams cfg)) history)
    (hEvents : ∀ event∈historyEvents (expertParams cfg) thread 39 history,∃ id : Nat,e.events[id]?=some event) :
    historyAccumulator history=partialDot (expertParams cfg).arena.d.toNat (expertParams cfg).arena.h.toNat
      (inputs ⟨row (expertParams cfg) thread,hr⟩) (weights (expertIndex (expertParams cfg) thread cfgValid.expertGrids)) ⟨col (expertParams cfg) thread,hc⟩ history.length:=by
  revert valid hEvents
  induction history with
  | nil=>
    intro valid hEvents
    exact (MoEExperts.partial_dot_zero (expertParams cfg).arena.d.toNat (expertParams cfg).arena.h.toNat
      (inputs ⟨row (expertParams cfg) thread,hr⟩) (weights (expertIndex (expertParams cfg) thread cfgValid.expertGrids))
      ⟨col (expertParams cfg) thread,hc⟩).symm
  | cons data earlier ih=>
    intro valid hEvents
    obtain ⟨previousValid,hlt,oa,ob,accessA,accessB⟩:=valid
    have hiA : row (expertParams cfg) thread*(expertParams cfg).arena.d.toNat+earlier.length<elements (expertParams cfg) 1:=
      matrix_cell_lt hr hlt
    have hiB : earlier.length*(expertParams cfg).arena.h.toNat+col (expertParams cfg) thread<
        elements (expertParams cfg) (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids):=by
      rw [MoEExperts.weight_buffer_elements (expertParams cfg) thread cfgValid.expertGrids]
      exact matrix_cell_lt hlt hc
    have actualA : MachineState.makeMemoryAccess (memory (expertParams cfg)) ((geometry (expertParams cfg)).threadId thread) .global
        (elementAddress (expertParams cfg) 1 (row (expertParams cfg) thread*(expertParams cfg).arena.d.toNat+earlier.length))
        ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA:=by
      simpa only [input_x_pointer_closed (expertParams cfg) thread cfgValid.expertRowNoWrap] using accessA
    have actualB : MachineState.makeMemoryAccess (memory (expertParams cfg)) ((geometry (expertParams cfg)).threadId thread) .global
        (elementAddress (expertParams cfg) (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids) (earlier.length*(expertParams cfg).arena.h.toNat+col (expertParams cfg) thread))
        ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB:=by
      simpa only [input_weight_pointer_closed (expertParams cfg) thread cfgValid.expertGrids cfgValid.expertColumnNoWrap] using accessB
    have sameA : data.readA=bufferAccess (expertParams cfg) 1 ⟨row (expertParams cfg) thread*(expertParams cfg).arena.d.toNat+earlier.length,hiA⟩
        (realBytes .f32 data.a) (HistoryTrace.address_buffer_no_wrap (expertParams cfg) (experts_address_facts cfg cfgValid) 1):=
      Except.ok.inj (actualA.symm.trans (HistoryTrace.address_buffer_access_valid (expertParams cfg) (experts_address_facts cfg cfgValid) thread
        1 ⟨row (expertParams cfg) thread*(expertParams cfg).arena.d.toNat+earlier.length,hiA⟩ (realBytes .f32 data.a)))
    have sameB : data.readB=bufferAccess (expertParams cfg) (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids)
        ⟨earlier.length*(expertParams cfg).arena.h.toNat+col (expertParams cfg) thread,hiB⟩ (realBytes .f32 data.b)
        (HistoryTrace.address_buffer_no_wrap (expertParams cfg) (experts_address_facts cfg cfgValid) (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids)):=
      Except.ok.inj (actualB.symm.trans (HistoryTrace.address_buffer_access_valid (expertParams cfg) (experts_address_facts cfg cfgValid) thread
        (MoEExperts.weightBuffer (expertParams cfg) thread cfgValid.expertGrids) ⟨earlier.length*(expertParams cfg).arena.h.toNat+col (expertParams cfg) thread,hiB⟩
        (realBytes .f32 data.b)))
    obtain ⟨idA,eventA⟩:=hEvents (inputEvent (expertParams cfg) thread (39+9*earlier.length+2) data.readA)
      (by simp [historyEvents])
    obtain ⟨idB,eventB⟩:=hEvents (inputEvent (expertParams cfg) thread (39+9*earlier.length+3) data.readB)
      (by simp [historyEvents])
    rw [sameA] at eventA
    rw [sameB] at eventB
    have valueA:=actual_history_experts_x_value cfg profile cfgValid trace complete w checks inputs inputBytes localInitial e snapshotFound thread
      ⟨row (expertParams cfg) thread,hr⟩ ⟨earlier.length,hlt⟩ data.a idA (39+9*earlier.length+2) hiA eventA
    have valueB:=actual_history_experts_weight_value cfg profile cfgValid trace complete w checks weights weightBytes localInitial e snapshotFound thread
      ⟨earlier.length,hlt⟩ ⟨col (expertParams cfg) thread,hc⟩ data.b idB (39+9*earlier.length+3) hiB eventB
    have previousEvents : ∀ event∈historyEvents (expertParams cfg) thread 39 earlier,∃ id : Nat,e.events[id]?=some event:=by
      intro event member
      exact hEvents event (List.mem_append_left _ member)
    rw [historyAccumulator,valueA,valueB,ih previousValid previousEvents]
    exact (partial_dot_step (expertParams cfg).arena.d.toNat (expertParams cfg).arena.h.toNat (inputs ⟨row (expertParams cfg) thread,hr⟩)
      (weights (expertIndex (expertParams cfg) thread cfgValid.expertGrids)) ⟨col (expertParams cfg) thread,hc⟩ earlier.length hlt).symm

theorem actual_history_experts_selected_product
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (inputBytes : ∀ r : Fin cfg.arena.n.toNat,∀ k : Fin cfg.arena.d.toNat,∀ j : Fin 4,
      initial ⟨4,4*(r.val*cfg.arena.d.toNat+k.val)+j.val⟩=realBytes .f32 (inputs r k) j)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (weightBytes : ∀ expert : Fin 2,∀ k : Fin cfg.arena.d.toNat,∀ c : Fin cfg.arena.h.toNat,∀ j : Fin 4,
      initial ⟨5+expert.val,4*(k.val*cfg.arena.h.toNat+c.val)+j.val⟩=realBytes .f32 (weights expert k c) j)
    (localInitial : InitialMemory) (e : ObservedExecution (kernel (expertParams cfg) profile localInitial))
    (snapshotFound : trace.snapshots[1]?=some ⟨kernel (expertParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (geometry (expertParams cfg))) (d : ThreadData)
    (valid : d.valid (expertParams cfg) thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final (expertParams cfg) thread)
    (value : BitVec 32) (route : MemoryAccess SymbolicByte) (history : List IterationData)
    (write : MemoryAccess SymbolicByte) (kind : d.outcome=.selected value route history write) :
    ∃ (hr : row (expertParams cfg) thread<(expertParams cfg).arena.n.toNat) (hc : col (expertParams cfg) thread<(expertParams cfg).arena.h.toNat),
      historyAccumulator history=MoEPipeline.dot (expertParams cfg).arena.d.toNat (expertParams cfg).arena.h.toNat
        (inputs ⟨row (expertParams cfg) thread,hr⟩) (weights (expertIndex (expertParams cfg) thread cfgValid.expertGrids)) ⟨col (expertParams cfg) thread,hc⟩:=by
  have facts:=valid.2
  rw [kind] at facts
  have hr:=active_row_lt (expertParams cfg) thread cfgValid.expertRowNoWrap facts.1
  have hc:=active_col_lt (expertParams cfg) thread cfgValid.expertColumnNoWrap facts.2.1
  have result:=actual_history_experts_history_product cfg profile cfgValid trace complete w checks inputs inputBytes weights weightBytes localInitial e snapshotFound thread
    (selectedEntry (expertParams cfg) thread (d.state (expertParams cfg) thread) value route) hr hc history facts.2.2.2.2.2.1
    (fun event member=>history_event_for_data (expertParams cfg) profile localInitial e thread d valid final value route history write kind event member)
  rw [facts.2.2.2.2.1] at result
  exact ⟨hr,hc,result.trans (MoEExperts.partial_dot_final (expertParams cfg).arena.d.toNat
    (expertParams cfg).arena.h.toNat (inputs ⟨row (expertParams cfg) thread,hr⟩)
    (weights (expertIndex (expertParams cfg) thread cfgValid.expertGrids))
    ⟨col (expertParams cfg) thread,hc⟩)⟩

#print axioms actual_history_experts_history_product
#print axioms actual_history_experts_selected_product
end MoEPipeline
