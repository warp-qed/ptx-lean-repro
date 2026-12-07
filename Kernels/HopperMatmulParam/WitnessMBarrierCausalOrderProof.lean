import Kernels.HopperMatmulParam.WitnessHistoryClockOrderProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_mbarrier_phase_sw_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (first last : Nat)
    (edge : (w.graph (matrixObserved p profile initial a b pre)).mbarrierPhaseSW
      (matrixMBarrierMatching p profile initial a b pre) first last) :
    (matrixGraphClockKey p profile initial a b pre w first).Before
      (matrixGraphClockKey p profile initial a b pre w last) := by
  obtain ⟨object,ai,wi,ar,wr,wait,state,firstPosition,lastPosition,before,firstRecord,lastRecord,
    release,acquire,operation,active,epoch,observes,strong⟩ := edge
  obtain ⟨stage,rfl,firstHere⟩ := matrix_matching_position_stage p profile initial a b pre object ai first firstPosition
  have lastHere : (matrixStageHistory p profile initial a b pre stage)[wi]? = some last := by
    simpa only [ExecutionGraph.mbarrierPosition,matrix_matching_history] using lastPosition
  have lastBound := (List.getElem?_eq_some_iff.mp lastHere).1
  obtain ⟨lastPhase,lastSlot,lastIndex,lastLookup⟩ :=
    matrix_history_positive_index p profile initial a b pre stage wi (by omega) lastBound
  have lastIdEq := Option.some.inj (lastHere.symm.trans lastLookup)
  rw [lastIdEq] at lastRecord
  have lastRecordEq := Option.some.inj
    ((matrix_phase_slot_record p profile initial a b pre w stage lastPhase lastSlot).symm.trans lastRecord)
  rw [←lastRecordEq] at operation
  have waitSlot : 3 ≤ lastSlot.val := by
    by_contra wrong
    have choices : lastSlot.val = 0 ∨ lastSlot.val = 1 ∨ lastSlot.val = 2 := by omega
    rcases choices with zero | one | two
    · simp [matrixPhaseRecord,zero] at operation
    · simp [matrixPhaseRecord,one] at operation
    · simp [matrixPhaseRecord,two] at operation
  by_cases firstZero : ai = 0
  · subst ai
    have initHere : (matrixStageHistory p profile initial a b pre stage)[0]? =
        some (matrixInitId p profile initial a b pre stage) := rfl
    have firstIdEq := Option.some.inj (firstHere.symm.trans initHere)
    rw [firstIdEq] at firstRecord
    have firstRecordEq := Option.some.inj
      ((matrix_init_id_record p profile initial a b pre w stage).symm.trans firstRecord)
    rw [←firstRecordEq] at release
    simp [MBarrierRecord.hasRelease] at release
  · have firstBound := (List.getElem?_eq_some_iff.mp firstHere).1
    obtain ⟨firstPhase,firstSlot,firstIndex,firstLookup⟩ :=
      matrix_history_positive_index p profile initial a b pre stage ai (by omega) firstBound
    have firstIdEq := Option.some.inj (firstHere.symm.trans firstLookup)
    rw [firstIdEq] at firstRecord
    have firstRecordEq := Option.some.inj
      ((matrix_phase_slot_record p profile initial a b pre w stage firstPhase firstSlot).symm.trans firstRecord)
    rw [←firstRecordEq] at release
    have releaseSlot : firstSlot.val < 3 := by
      by_contra wrong
      have zero : firstSlot.val ≠ 0 := by omega
      have one : firstSlot.val ≠ 1 := by omega
      have two : firstSlot.val ≠ 2 := by omega
      simp [matrixPhaseRecord,zero,one,two,MBarrierRecord.hasRelease] at release
    have phases : firstPhase.val ≤ lastPhase.val := by
      have firstInside := firstSlot.isLt
      have lastInside := lastSlot.isLt
      omega
    have tiles : stageTile p stage firstPhase ≤ stageTile p stage lastPhase := by
      change 2*firstPhase.val+stage.val ≤ 2*lastPhase.val+stage.val
      omega
    rw [firstIdEq,lastIdEq,matrix_phase_wait_key p profile initial a b pre w stage lastPhase lastSlot waitSlot]
    exact clock_key_before_then_not_after
      (matrix_phase_release_key_before_wait p profile initial a b pre w stage firstPhase firstSlot releaseSlot)
      (matrix_wait_keys_monotone p _ _ tiles)

/-- Every remaining primitive generator respects the SAME actual proof key. -/
theorem matrix_primitive_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (first last : Nat)
    (edge : MatrixPrimitiveOrder (w.graph (matrixObserved p profile initial a b pre))
      (matrixCtaMatching p profile initial a b pre w) (matrixMBarrierMatching p profile initial a b pre) first last) :
    (matrixGraphClockKey p profile initial a b pre w first).Before
      (matrixGraphClockKey p profile initial a b pre w last) := by
  rcases edge with po | cta | api | phase | issue | group | proxy
  · exact matrix_po_clock_key p profile initial a b pre w first last po
  · exact matrix_cta_sw_clock_key p profile initial a b pre w first last cta
  · exact matrix_api_completion_clock_key p profile initial a b pre w first last api
  · exact matrix_mbarrier_phase_sw_clock_key p profile initial a b pre w first last phase
  · exact matrix_async_issue_order_clock_key p profile initial a b pre w first last issue
  · exact matrix_group_completion_clock_key p profile initial a b pre w first last group
  · exact matrix_wgmma_proxy_fence_clock_key p profile initial a b pre w first last proxy

/-- Full COMMON BC, including every construct edge, not merely PO. Empty SC
is the actual chosen witness relation; no SC axiom or schedule is added. -/
theorem matrix_base_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (empty : w.sc = fun _ _ => False) (first last : Nat)
    (path : (w.graph (matrixObserved p profile initial a b pre)).wgmmaAwareBaseCausality
      (matrixCtaMatching p profile initial a b pre w) (matrixMBarrierMatching p profile initial a b pre) first last) :
    (matrixGraphClockKey p profile initial a b pre w first).Before
      (matrixGraphClockKey p profile initial a b pre w last) := by
  have primitive := graph_source_base_primitive_path p profile initial a b pre
    (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre) w empty
    (matrixCtaMatching p profile initial a b pre w) (matrixMBarrierMatching p profile initial a b pre) first last path
  apply Rel.tc_of_transitive (r := fun x y =>
    (matrixGraphClockKey p profile initial a b pre w x).Before (matrixGraphClockKey p profile initial a b pre w y))
    (fun {_ _ _} h k => clock_key_before_transitive h k)
  apply Rel.tc_mono ?_ primitive
  intro x y edge
  exact matrix_primitive_clock_key p profile initial a b pre w x y edge

/-- Actual common mbarrier serialization is compatible with FULL BC on
the original candidate. No CandidateConstraints or memory-law premise. -/
theorem matrix_mbarrier_causality_compatible
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (empty : w.sc = fun _ _ => False) :
    ExecutionGraph.mbarrierCausalityCompatible (matrixMBarrierMatching p profile initial a b pre)
      ((w.graph (matrixObserved p profile initial a b pre)).wgmmaAwareBaseCausality
        (matrixCtaMatching p profile initial a b pre w) (matrixMBarrierMatching p profile initial a b pre)) := by
  intro object first last firstId lastId firstPosition lastPosition path
  have increasing := matrix_base_clock_key p profile initial a b pre w empty firstId lastId path
  by_contra wrong
  have reverse := matrix_matching_clock_monotone p profile initial a b pre w
    object last first lastId firstId lastPosition firstPosition (by omega)
  exact clock_key_before_not_reverse increasing reverse

#print axioms matrix_mbarrier_phase_sw_clock_key
#print axioms matrix_base_clock_key
#print axioms matrix_mbarrier_causality_compatible
end HopperMatmulParam.Witness
