import Kernels.HopperMatmulParam.WitnessMBarrierLifecycleProof
import Kernels.HopperMatmulParam.AllBarrierGraphProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_no_token_wait
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (record : MBarrierRecord)
    (wait : MBarrierWaitRecord) (token : BitVec 64)
    (found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record)
    (operation : record.operation = .wait wait) (target : wait.target = .token token) : False := by
  rcases graph_mbarrier_record_shape p profile initial a b pre
      (matrixObserved p profile initial a b pre) w
      (matrix_observed_complete p profile initial a b pre) id record found with
    ⟨thread,point,here,shape⟩ | completion
  · cases shape with
    | «initialize» stage producer identity => cases operation
    | arrive stage producer identity => cases operation
    | wait counter success => cases operation; cases target
  · obtain ⟨bytes,updated,semantics,scope⟩ := completion
    rw [updated] at operation
    cases operation

/-- Reuse is witnessed by a REAL successful producer wait in the immediately
preceding phase of the SAME object/lifetime, not by parity coincidence. -/
theorem matrix_matching_primary_reuse
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (count : Nat) (drop : Bool) (tx : Nat) (noComplete : Bool) (token : Option (BitVec 64))
    (state : MBarrierCounts)
    (position : ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre)
      object index id)
    (found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record)
    (operation : record.operation = .update (.arrive count drop tx noComplete) token)
    (active : ((matrixMBarrierMatching p profile initial a b pre).state object index).active = some state)
    (positive : 0 < state.primary) :
    ∃ waitIndex waitId waitRecord wait waitState,
      waitIndex < index ∧
      ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre)
        object waitIndex waitId ∧
      (w.graph (matrixObserved p profile initial a b pre)).mbarrier? waitId = some waitRecord ∧
      waitRecord.operation = .wait wait ∧ wait.success = true ∧
      ((matrixMBarrierMatching p profile initial a b pre).state object waitIndex).waitObservesPrimary
        (state.primary-1) ((matrixMBarrierMatching p profile initial a b pre).selectedPhase waitId) wait ∧
      ((matrixMBarrierMatching p profile initial a b pre).state object waitIndex).active = some waitState ∧
      ((matrixMBarrierMatching p profile initial a b pre).state object waitIndex).epoch =
        ((matrixMBarrierMatching p profile initial a b pre).state object index).epoch := by
  obtain ⟨stage,rfl,actual⟩ := matrix_matching_position_stage p profile initial a b pre object index id position
  by_cases first : index = 0
  · subst index
    have initialHere : (matrixStageHistory p profile initial a b pre stage)[0]? =
        some (matrixInitId p profile initial a b pre stage) := rfl
    have idEq := Option.some.inj (actual.symm.trans initialHere)
    subst id
    have recordEq := Option.some.inj ((matrix_init_id_record p profile initial a b pre w stage).symm.trans found)
    subst record
    cases operation
  · have bound := (List.getElem?_eq_some_iff.mp actual).1
    obtain ⟨phase,slot,indexEq,lookup⟩ :=
      matrix_history_positive_index p profile initial a b pre stage index (by omega) bound
    have idEq := Option.some.inj (actual.symm.trans lookup)
    subst id
    have recordEq := Option.some.inj
      ((matrix_phase_slot_record p profile initial a b pre w stage phase slot).symm.trans found)
    subst record
    have slotZero : slot.val = 0 := by
      by_contra notZero
      unfold matrixPhaseRecord at operation
      simp only [notZero,↓reduceIte] at operation
      split_ifs at operation <;> cases operation
    have atIndex := congrArg matrixStageState indexEq
    have currentLife : (matrixMBarrierMatching p profile initial a b pre).state (stageObject stage) index =
        phaseLife phase.val 1 0 := by
      rw [matrix_matching_state,atIndex,matrix_stage_state_at]
      simp only [slotZero,↓reduceIte]
    rw [currentLife] at active
    have stateEq : state = phaseCounts phase.val 1 0 := (Option.some.inj active).symm
    subst state
    change 0 < phase.val at positive
    let previous : Fin (stageTileCount p stage) := ⟨phase.val-1,by have upper := phase.isLt; omega⟩
    let waitIndex := 1+131*previous.val+3
    let waitId := matrixPhaseSlotId p profile initial a b pre stage previous (3:Fin 131)
    let waitRecord := matrixPhaseRecord p stage previous.val (3:Fin 131)
    have waitPosition : ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre)
        (stageObject stage) waitIndex waitId := by
      change ((matrixMBarrierMatching p profile initial a b pre).history (stageObject stage))[waitIndex]? = some waitId
      rw [matrix_matching_history]
      exact matrix_stage_history_phase_get p profile initial a b pre stage previous (3:Fin 131)
    have waitLife : (matrixMBarrierMatching p profile initial a b pre).state (stageObject stage) waitIndex =
        phaseLife (previous.val+1) 1 0 := by
      rw [matrix_matching_state]
      simpa only [waitIndex,show (3:Fin 131).val = 3 from rfl,Nat.reduceEqDiff,↓reduceIte] using
        matrix_stage_state_at previous.val (3:Fin 131)
    refine ⟨waitIndex,waitId,waitRecord,phaseWait previous.val,phaseCounts (previous.val+1) 1 0,
      ?_,waitPosition,matrix_phase_slot_record p profile initial a b pre w stage previous (3:Fin 131),
      rfl,rfl,?_,?_,?_⟩
    · dsimp only [waitIndex,previous]
      rw [slotZero] at indexEq
      omega
    · apply Or.inl
      refine ⟨rfl,?_⟩
      change matrixSelectedPhase p profile initial a b pre waitId = phase.val-1
      rw [matrix_selected_phase_at p profile initial a b pre w stage previous (3:Fin 131)]
    · rw [waitLife]
      rfl
    · rw [waitLife,currentLife]
      rfl

#print axioms matrix_no_token_wait
#print axioms matrix_matching_primary_reuse
end HopperMatmulParam.Witness
