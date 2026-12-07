import Kernels.HopperMatmulParam.WitnessStageHistory
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def matrixPhaseOperation (phase : Nat) (slot : Fin 131) : MBarrierOperation :=
  if slot.val=0 then .update (.arrive 1 false 2304 false) none
  else if slot.val=1 then .update (.completeTx 2048) none
  else if slot.val=2 then .update (.completeTx 256) none
  else .wait (phaseWait phase)

theorem matrix_stage_state_next (phase : Nat) (slot : Fin 131) :
    matrixStageState (1+131*phase+slot.val+1)=
      if slot.val=0 then phaseLife phase 0 2304
      else if slot.val=1 then phaseLife phase 0 256
      else phaseLife (phase+1) 1 0 := by
  by_cases last : slot.val=130
  · have same : 1+131*phase+slot.val+1=1+131*(phase+1)+(0:Fin 131).val := by omega
    rw [same,matrix_stage_state_at]
    simp [last]
  · have bound:=slot.isLt
    let next : Fin 131:=⟨slot.val+1,by omega⟩
    have actual:=matrix_stage_state_at phase next
    have positive : next.val≠0:=by dsimp only [next];omega
    have one : next.val=1 ↔ slot.val=0:=by dsimp only [next];omega
    have two : next.val=2 ↔ slot.val=1:=by dsimp only [next];omega
    simp only [positive,↓reduceIte,one,two] at actual
    simpa only [next,Fin.val_mk,Nat.add_assoc] using actual

/-- Every operation in a 131-event phase block is checked against the COMMON
lifecycle algebra, including the transition across the block boundary. The
actual graph event IDs and records are connected separately. -/
theorem matrix_stage_phase_transition (phase : Nat) (slot : Fin 131) :
    (matrixStageState (1+131*phase+slot.val)).apply phase (matrixPhaseOperation phase slot)=
      .ok (matrixStageState (1+131*phase+slot.val+1)) := by
  rw [matrix_stage_state_at,matrix_stage_state_next]
  by_cases first : slot.val=0
  · simp only [matrixPhaseOperation,first,↓reduceIte]
    exact phase_arrive phase
  · by_cases second : slot.val=1
    · simp only [matrixPhaseOperation,first,second,↓reduceIte]
      exact phase_complete_a phase
    · by_cases third : slot.val=2
      · simp only [matrixPhaseOperation,first,second,third,↓reduceIte]
        exact phase_complete_b phase
      · simp only [matrixPhaseOperation,first,second,third,↓reduceIte]
        exact phase_wait phase

theorem matrix_stage_initial_transition :
    (matrixStageState 0).apply 0 (.initialize .v0 1)=.ok (matrixStageState 1) := by
  have first:=matrix_stage_state_at 0 (0:Fin 131)
  have ready : matrixStageState 1=phaseLife 0 1 0 := by simpa using first
  change MBarrierLife.initial.apply 0 (.initialize .v0 1)=_
  rw [ready]
  exact phase_initialize

#print axioms matrix_stage_phase_transition
#print axioms matrix_stage_initial_transition
end HopperMatmulParam.Witness
