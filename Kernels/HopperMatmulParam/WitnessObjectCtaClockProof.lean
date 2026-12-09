import Kernels.HopperMatmulParam.WitnessProxyCausalOrderProof
import Kernels.HopperMatmulParam.WitnessCollectiveProjectionProof
import Kernels.HopperMatmulParam.WitnessObjectIndexProof
import Kernels.HopperMatmulParam.WitnessObjectProgramClockProof
import Common.Proof.Observation.ObservedPrefixEventRules
import Mathlib.Data.List.Sort
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- The actual CTA following an object-log wait is exactly ten dynamic
instruction positions later, derived from its retained single-poll snapshot. -/
theorem matrix_object_iteration_cta_clock_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (item : ObjectIteration)
    (actual : ObjectIterationSource p initial profile thread (matrixOracle p initial a b thread)
      p.slices (producerFlag p thread) item) :
    item.clock+10 ∈ matrixCtaClocks p profile initial a b pre thread := by
  let e := matrixObserved p profile initial a b pre
  let O := matrixOracle p initial a b thread
  obtain ⟨index,entry,snapshot,maps,single,clock,refills⟩ := actual
  have waitClock := selected_iteration_wait_clock snapshot single (kernel_admitted p profile initial).instructions
  have commitClock := selected_iteration_commit_clock snapshot single (kernel_admitted p profile initial).instructions
  have ctaClock : snapshot.computed.issued.instruction+2 = item.clock+10 := by
    rw [clock]
    omega
  have ctaMember : sourceCtaPoint p thread (item.clock+10) ∈ sourceCtaPoints false snapshot.computed.final.events := by
    rw [snapshot.computed.source_cta_points false]
    apply List.mem_append_right
    rw [ctaClock]
    exact List.mem_singleton.mpr rfl
  obtain ⟨event,member,projected⟩ := List.mem_filterMap.mp ctaMember
  have running : snapshot.computed.final.status = .running :=
    snapshot.refillData.source_status.symm.trans snapshot.refillRunning
  have before := MachineState.running_index_before_exit program (geometry p) thread profile (memory p initial) O
    (e.execution.steps thread) (index+snapshot.computed.steps) (matrix_observed_complete p profile initial a b pre thread) (by
      change (runState p profile initial thread O (index+snapshot.computed.steps)).status = .running
      rw [snapshot.computeRun.finalRun]
      exact running)
  have prefixMember : event ∈ (runState p profile initial thread O (index+snapshot.computed.steps)).events := by
    rw [snapshot.computeRun.finalRun]
    exact member
  have finalMember := MachineState.run_event_mem_of_le program (geometry p) thread profile (memory p initial) O
    (kernel_admitted p profile initial).instructions (index+snapshot.computed.steps) (e.execution.steps thread)
    (by omega) event prefixMember
  have fullProjection : sourceCtaPoint p thread (item.clock+10) ∈ sourceCtaPoints false (e.execution.finalState thread).events :=
    List.mem_filterMap.mpr ⟨event,finalMember,projected⟩
  rw [matrix_cta_points_projection p profile initial a b pre thread false] at fullProjection
  obtain ⟨actualClock,inClocks,equal⟩ := List.mem_map.mp fullProjection
  have clockEq : actualClock = item.clock+10 := by
    simpa only [sourceCtaPoint] using congrArg (fun item => item.1.instruction) equal
  simpa only [clockEq] using inClocks

theorem matrix_object_cta_clock_list
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    [firstBarrierSteps p thread+1] ++
      (matrixObjectLog p profile initial a b pre thread).map (fun item => item.clock+10) =
      matrixCtaClocks p profile initial a b pre thread := by
  let source := [firstBarrierSteps p thread+1] ++
    (matrixObjectLog p profile initial a b pre thread).map (fun item => item.clock+10)
  have ordered : source.Pairwise (· < ·) := by
    change ([firstBarrierSteps p thread+1] ++ _).Pairwise _
    rw [List.singleton_append]
    apply List.Pairwise.cons
    · intro clock member
      obtain ⟨item,here,rfl⟩ := List.mem_map.mp member
      have lower := matrix_object_log_lower p profile initial a b pre thread item here
      unfold firstBarrierSteps prefillSteps at *
      cases flag : producerFlag p thread <;> simp only [flag,Bool.false_eq_true,↓reduceIte] at * <;> omega
    · exact (matrix_object_log_strong_spaced p profile initial a b pre thread).map
        (fun item => item.clock+10) (fun first last before => by
          have earlier : first.clock < last.clock := by omega
          exact Nat.add_lt_add_right earlier 10)
  have included : source ⊆ matrixCtaClocks p profile initial a b pre thread := by
    intro clock member
    rcases List.mem_append.mp member with head | tail
    · have equal := List.mem_singleton.mp head
      subst clock
      exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
    · obtain ⟨item,here,rfl⟩ := List.mem_map.mp tail
      exact matrix_object_iteration_cta_clock_mem p profile initial a b pre thread item
        ((matrix_object_log_spec p profile initial a b pre thread).2.2.1 item here)
  have sublist := List.sublist_of_subperm_of_pairwise (List.subperm_of_subset ordered.nodup included)
    ordered (matrix_cta_clocks_ordered p profile initial a b pre thread)
  have lengths : source.length = (matrixCtaClocks p profile initial a b pre thread).length := by
    simp only [source,List.length_append,List.length_singleton,List.length_map]
    rw [(matrix_object_log_spec p profile initial a b pre thread).2.1,matrix_cta_clocks_length]
  exact sublist.eq_of_length lengths

theorem matrix_wait_clock_next_cta
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    (matrixCtaClocks p profile initial a b pre thread)[tile.val+1]'(by
      rw [matrix_cta_clocks_length]; omega) =
      matrixWaitClock p profile initial a b pre thread tile+10 := by
  simp only [←matrix_object_cta_clock_list,List.singleton_append,List.getElem_cons_succ,List.getElem_map,
    matrixWaitClock,matrixObjectIteration]

#print axioms matrix_object_iteration_cta_clock_mem
#print axioms matrix_object_cta_clock_list
#print axioms matrix_wait_clock_next_cta
end HopperMatmulParam.Witness
