import Kernels.MoEExperts.InputValueProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

noncomputable def partialDot (D H : Nat) (input : Fin D → ℝ)
    (weight : Fin D → Fin H → ℝ) (column : Fin H) (count : Nat) : ℝ :=
  ∑ k ∈ Finset.range count,if h : k<D then input ⟨k,h⟩*weight ⟨k,h⟩ column else 0

theorem partial_dot_zero (D H : Nat) (input : Fin D → ℝ)
    (weight : Fin D → Fin H → ℝ) (column : Fin H) :
    partialDot D H input weight column 0=0:=by simp [partialDot]
theorem partial_dot_step (D H : Nat) (input : Fin D → ℝ)
    (weight : Fin D → Fin H → ℝ) (column : Fin H) (k : Nat) (hk : k<D) :
    partialDot D H input weight column (k+1)=
      input ⟨k,hk⟩*weight ⟨k,hk⟩ column+partialDot D H input weight column k:=by
  simp only [partialDot,Finset.sum_range_succ,dite_eq_left hk]
  ring
theorem partial_dot_final (D H : Nat) (input : Fin D → ℝ)
    (weight : Fin D → Fin H → ℝ) (column : Fin H) :
    partialDot D H input weight column D=MoEPipeline.dot D H input weight column:=by
  classical
  simpa [partialDot,MoEPipeline.dot] using
    (Finset.sum_fin_eq_sum_range (fun k : Fin D=>input k*weight k column)).symm

theorem consistent_history_product (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (entry : MachineState)
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (history : List IterationData)
    (valid : HistoryValid p thread (e.execution.oracle thread) entry p.arena.d
      (p.arena.pointer 3+xRowBytes p thread)
      (selectedWeight p thread+columnBytes p thread) (strideBytes p) history)
    (hEvents : ∀ event∈historyEvents p thread 39 history,∃ id : Nat,e.events[id]?=some event) :
    historyAccumulator history=partialDot p.arena.d.toNat p.arena.h.toNat
      (inputs ⟨row p thread,hr⟩) (weights (expertIndex p thread pre.expertGrids)) ⟨col p thread,hc⟩ history.length:=by
  revert valid hEvents
  induction history with
  | nil=>
    intro valid hEvents
    simp [historyAccumulator,partial_dot_zero]
  | cons data earlier ih=>
    intro valid hEvents
    obtain ⟨previousValid,hlt,oa,ob,accessA,accessB⟩:=valid
    have hiA : row p thread*p.arena.d.toNat+earlier.length<elements p 1:=
      matrix_cell_lt hr hlt
    have hiB : earlier.length*p.arena.h.toNat+col p thread<
        elements p (weightBuffer p thread pre.expertGrids):=by
      rw [weight_buffer_elements]
      exact matrix_cell_lt hlt hc
    have actualA : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p 1 (row p thread*p.arena.d.toNat+earlier.length))
        ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA:=by
      simpa only [input_x_pointer_closed p thread pre.rowNoWrap] using accessA
    have actualB : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p (weightBuffer p thread pre.expertGrids) (earlier.length*p.arena.h.toNat+col p thread))
        ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB:=by
      simpa only [input_weight_pointer_closed p thread pre.expertGrids pre.columnNoWrap] using accessB
    have sameA : data.readA=bufferAccess p 1 ⟨row p thread*p.arena.d.toNat+earlier.length,hiA⟩
        (realBytes .f32 data.a) (buffer_no_wrap p initial routes inputs weights pre 1):=
      Except.ok.inj (actualA.symm.trans (buffer_access_valid p initial routes inputs weights pre thread
        1 ⟨row p thread*p.arena.d.toNat+earlier.length,hiA⟩ (realBytes .f32 data.a)))
    have sameB : data.readB=bufferAccess p (weightBuffer p thread pre.expertGrids)
        ⟨earlier.length*p.arena.h.toNat+col p thread,hiB⟩ (realBytes .f32 data.b)
        (buffer_no_wrap p initial routes inputs weights pre (weightBuffer p thread pre.expertGrids)):=
      Except.ok.inj (actualB.symm.trans (buffer_access_valid p initial routes inputs weights pre thread
        (weightBuffer p thread pre.expertGrids) ⟨earlier.length*p.arena.h.toNat+col p thread,hiB⟩
        (realBytes .f32 data.b)))
    obtain ⟨idA,eventA⟩:=hEvents (inputEvent p thread (39+9*earlier.length+2) data.readA)
      (by simp [historyEvents])
    obtain ⟨idB,eventB⟩:=hEvents (inputEvent p thread (39+9*earlier.length+3) data.readB)
      (by simp [historyEvents])
    rw [sameA] at eventA
    rw [sameB] at eventB
    have valueA:=consistent_x_value p profile initial routes inputs weights pre e consistent complete thread
      ⟨row p thread,hr⟩ ⟨earlier.length,hlt⟩ data.a idA (39+9*earlier.length+2) hiA eventA
    have valueB:=consistent_weight_value p profile initial routes inputs weights pre e consistent complete thread
      ⟨earlier.length,hlt⟩ ⟨col p thread,hc⟩ data.b idB (39+9*earlier.length+3) hiB eventB
    have previousEvents : ∀ event∈historyEvents p thread 39 earlier,∃ id : Nat,e.events[id]?=some event:=by
      intro event member
      exact hEvents event (List.mem_append_left _ member)
    rw [historyAccumulator,valueA,valueB,ih previousValid previousEvents]
    exact (partial_dot_step p.arena.d.toNat p.arena.h.toNat (inputs ⟨row p thread,hr⟩)
      (weights (expertIndex p thread pre.expertGrids)) ⟨col p thread,hc⟩ earlier.length hlt).symm

theorem consistent_selected_product (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final p thread)
    (value : BitVec 32) (route : MemoryAccess SymbolicByte) (history : List IterationData)
    (write : MemoryAccess SymbolicByte) (kind : d.outcome=.selected value route history write) :
    ∃ (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat),
      historyAccumulator history=MoEPipeline.dot p.arena.d.toNat p.arena.h.toNat
        (inputs ⟨row p thread,hr⟩) (weights (expertIndex p thread pre.expertGrids)) ⟨col p thread,hc⟩:=by
  have facts:=valid.2
  rw [kind] at facts
  have hr:=active_row_lt p thread pre.rowNoWrap facts.1
  have hc:=active_col_lt p thread pre.columnNoWrap facts.2.1
  have result:=consistent_history_product p profile initial routes inputs weights pre e consistent complete thread
    (selectedEntry p thread (d.state p thread) value route) hr hc history facts.2.2.2.2.2.1
    (fun event member=>history_event_for_data p profile initial e thread d valid final value route history write kind event member)
  rw [facts.2.2.2.2.1,partial_dot_final] at result
  exact ⟨hr,hc,result⟩

#print axioms partial_dot_zero
#print axioms partial_dot_step
#print axioms partial_dot_final
#print axioms consistent_history_product
#print axioms consistent_selected_product
end MoEExperts
