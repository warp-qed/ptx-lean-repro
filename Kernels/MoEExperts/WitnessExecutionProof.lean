import Kernels.MoEExperts.WitnessAccessProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

noncomputable def witnessData (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p)) : ThreadData:=
  ⟨witnessAnswers p,
    if hr : row p thread<p.arena.n.toNat then
      if hc : col p thread<p.arena.h.toNat then
        let value:=BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val
        let route:=witnessRoute p initial routes inputs weights pre thread hr
        if routes ⟨row p thread,hr⟩=expertIndex p thread pre.expertGrids then
          let history:=witnessHistory p initial routes inputs weights pre thread hr hc p.arena.d.toNat (by omega)
          .selected value route history (witnessWrite p initial routes inputs weights pre thread hr hc (historyAccumulator history))
        else .unselected value route (witnessWrite p initial routes inputs weights pre thread hr hc 0)
      else .colInactive
    else .rowInactive⟩

theorem witness_data_valid (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p)) :
    (witnessData p initial routes inputs weights pre thread).valid p thread
      (witnessOracle p routes inputs weights pre.expertGrids thread):=by
  have rowBool:=row_inactive_nat p thread pre.rowNoWrap
  have colBool:=col_inactive_nat p thread pre.columnNoWrap
  by_cases hr : row p thread<p.arena.n.toNat
  · by_cases hc : col p thread<p.arena.h.toNat
    · have activeRow : rowInactive p thread p.arena.n=false:=by rw [rowBool];exact decide_eq_false (by omega)
      have activeCol : colInactive p thread p.arena.h=false:=by rw [colBool];exact decide_eq_false (by omega)
      by_cases selected : routes ⟨row p thread,hr⟩=expertIndex p thread pre.expertGrids
      · simp only [witnessData,hr,hc,ite_eq_left selected,reduceDIte,reduceIte,ThreadData.valid]
        refine ⟨fun _=>rfl,activeRow,activeCol,?_,witness_route_valid p initial routes inputs weights pre thread hr,
          witness_history_length p initial routes inputs weights pre thread hr hc _ _,?_,?_⟩
        · rw [route_different_choice p thread pre.expertGrids]
          simp [selected]
        · exact witness_history_valid p initial routes inputs weights pre thread hr hc
            (selectedEntry p thread (parameterPrefix p thread (witnessAnswers p) 9)
              (BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val)
              (witnessRoute p initial routes inputs weights pre thread hr))
            (witness_entry_query p initial routes inputs weights pre thread hr hc) _ _
        · exact witness_write_valid p initial routes inputs weights pre thread hr hc _
      · simp only [witnessData,hr,hc,ite_eq_right selected,reduceDIte,reduceIte,ThreadData.valid]
        refine ⟨fun _=>rfl,activeRow,activeCol,?_,witness_route_valid p initial routes inputs weights pre thread hr,
          witness_write_valid p initial routes inputs weights pre thread hr hc 0⟩
        rw [route_different_choice p thread pre.expertGrids]
        simp [selected]
    · simp only [witnessData,hr,hc,reduceDIte,ThreadData.valid]
      refine ⟨fun _=>rfl,?_,?_⟩
      · rw [rowBool];exact decide_eq_false (by omega)
      · rw [colBool];exact decide_eq_true (by omega)
  · simp only [witnessData,hr,reduceDIte,ThreadData.valid]
    refine ⟨fun _=>rfl,?_⟩
    rw [rowBool];exact decide_eq_true (by omega)

theorem witness_data_answers (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p)) :
    (witnessData p initial routes inputs weights pre thread).oracleAnswers
      (witnessOracle p routes inputs weights pre.expertGrids thread):=by
  constructor
  · intro slot;exact witness_oracle_parameters p routes inputs weights pre.expertGrids thread slot
  · by_cases hr : row p thread<p.arena.n.toNat
    · by_cases hc : col p thread<p.arena.h.toNat
      · by_cases selected : routes ⟨row p thread,hr⟩=expertIndex p thread pre.expertGrids <;>
          simp only [witnessData,hr,hc,selected,reduceDIte,reduceIte] <;>
          simpa only [selected] using witness_oracle_route p routes inputs weights pre.expertGrids thread hr
      · simp [witnessData,hr,hc]
    · simp [witnessData,hr]

def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) : ExecutionCandidate (kernel p profile initial):=
  ⟨witnessOracle p routes inputs weights pre.expertGrids,fun _=>47+9*p.arena.d.toNat⟩

theorem ThreadData.final_exited (d : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) :
    (d.final p thread).status=.exited:=by
  cases kind : d.outcome <;> simp [ThreadData.final,kind,selectedFinal,unselectedFinal,exitResult]

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) :
    (witnessExecution p profile initial routes inputs weights pre).Complete:=by
  intro thread
  have final:=run_thread_data p profile thread (witnessOracle p routes inputs weights pre.expertGrids thread)
    (witnessData p initial routes inputs weights pre thread) (witness_data_valid p initial routes inputs weights pre thread)
    (witness_data_answers p initial routes inputs weights pre thread)
  change (runState p profile thread (witnessOracle p routes inputs weights pre.expertGrids thread)
    (47+9*p.arena.d.toNat)).status=.exited
  rw [final]
  exact ThreadData.final_exited _ p thread

#print axioms witness_data_valid
#print axioms witness_data_answers
#print axioms ThreadData.final_exited
#print axioms witness_execution_complete
end MoEExperts
