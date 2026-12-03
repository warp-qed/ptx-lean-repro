import Kernels.MoECombine.ConstructiveRunProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def witnessAnswers (p : Params) : ∀ slot,ParameterAnswer slot:=expectedAnswer p
def witnessValue (p : Params) (input : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (thread : ThreadCoord (geometry p)) : ℝ :=
  if hr : row p thread<p.arena.n.toNat then
    if hc : col p thread<p.arena.h.toNat then input ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ else 0
  else 0
def witnessOracle (p : Params) (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (thread : ThreadCoord (geometry p)) : Oracle:=fun query=>
  if parameter : query<5 then .scalar (witnessAnswers p ⟨query,parameter⟩).value
  else if query=5 then .scalar (.real .f32 (witnessValue p first thread))
  else if query=6 then .scalar (.real .f32 (witnessValue p second thread))
  else .scalar (.bits 32 0)

noncomputable def witnessData (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (thread : ThreadCoord (geometry p)) : ThreadData :=
  ⟨witnessAnswers p,
    if hr : row p thread<p.arena.n.toNat then
      if hc : col p thread<p.arena.h.toNat then
        .active (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) (second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)
          (bufferAccess p 0 ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
            (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) (buffer_no_wrap p initial first second pre 0))
          (bufferAccess p 1 ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
            (realBytes .f32 (second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) (buffer_no_wrap p initial first second pre 1))
          (bufferAccess p 2 ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
            (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
              second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) (buffer_no_wrap p initial first second pre 2))
      else .colInactive
    else .rowInactive⟩

theorem witness_data_valid (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (thread : ThreadCoord (geometry p)) : (witnessData p initial first second pre thread).valid p thread := by
  have hrWord : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread pre.rowNoWrap
  have hcWord : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread pre.columnNoWrap
  have rowBool : rowInactive p thread p.arena.n=decide (p.arena.n.toNat≤row p thread):=by
    change decide (p.arena.n.toNat≤(rowWord p thread).toNat)=_
    rw [hrWord]
  have colBool : colInactive p thread p.arena.h=decide (p.arena.h.toNat≤col p thread):=by
    change decide (p.arena.h.toNat≤(colWord p thread).toNat)=_
    rw [hcWord]
  by_cases hr : row p thread<p.arena.n.toNat
  · by_cases hc : col p thread<p.arena.h.toNat
    · simp only [witnessData,hr,hc,reduceDIte,ThreadData.valid]
      refine ⟨fun _=>rfl,?_,?_,?_,?_,?_⟩
      · rw [rowBool];exact decide_eq_false (by omega)
      · rw [colBool];exact decide_eq_false (by omega)
      · have actual:=buffer_access_valid p initial first second pre thread 0
          ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
          (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩))
        rw [←data_pointer_closed p thread 0 pre.rowNoWrap pre.columnNoWrap] at actual
        exact actual
      · have actual:=buffer_access_valid p initial first second pre thread 1
          ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
          (realBytes .f32 (second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩))
        rw [←data_pointer_closed p thread 1 pre.rowNoWrap pre.columnNoWrap] at actual
        exact actual
      · have actual:=buffer_access_valid p initial first second pre thread 2
          ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
          (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
            second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩))
        rw [←data_pointer_closed p thread 2 pre.rowNoWrap pre.columnNoWrap] at actual
        exact actual
    · simp only [witnessData,hr,hc,reduceDIte,ThreadData.valid]
      refine ⟨fun _=>rfl,?_,?_⟩
      · rw [rowBool];exact decide_eq_false (by omega)
      · rw [colBool];exact decide_eq_true (by omega)
  · simp only [witnessData,hr,reduceDIte,ThreadData.valid]
    refine ⟨fun _=>rfl,?_⟩
    rw [rowBool];exact decide_eq_true (by omega)

theorem witness_data_answers (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (thread : ThreadCoord (geometry p)) :
    (witnessData p initial first second pre thread).oracleAnswers (witnessOracle p first second thread) := by
  constructor
  · intro slot;fin_cases slot <;> rfl
  · by_cases hr : row p thread<p.arena.n.toNat <;>
      by_cases hc : col p thread<p.arena.h.toNat <;>
      simp [witnessData,witnessOracle,witnessValue,hr,hc]

def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) :
    ExecutionCandidate (kernel p profile initial):=⟨witnessOracle p first second,fun _=>29⟩

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second) :
    (witnessExecution p profile initial first second).Complete := by
  intro thread
  have final:=run_thread_data p profile thread (witnessOracle p first second thread)
    (witnessData p initial first second pre thread) (witness_data_valid p initial first second pre thread)
    (witness_data_answers p initial first second pre thread)
  change (runState p profile thread (witnessOracle p first second thread) 29).status=.exited
  rw [final]
  by_cases hr : row p thread<p.arena.n.toNat <;>
    by_cases hc : col p thread<p.arena.h.toNat <;>
    simp [ThreadData.final,witnessData,hr,hc,exitResult,activeFinal]

#print axioms witness_data_valid
#print axioms witness_data_answers
#print axioms witness_execution_complete
end MoECombine
