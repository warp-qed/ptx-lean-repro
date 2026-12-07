import Kernels.HopperMatmulParam.WitnessObjectFamily
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_iteration_refill_event_family
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat)
    (event : Event SymbolicByte)
    (member : event ∈ (matrixObjectIteration p profile initial a b pre thread tile).refills) :
    MatrixObjectEvent p profile initial a b pre event := by
  have actual := matrix_object_iteration_source p profile initial a b pre thread tile
  obtain ⟨index,entry,snapshot,single,clock,refills⟩ :=
    object_iteration_original_refill p initial profile a b pre thread
      (matrixOracle p initial a b thread) p.slices (producerFlag p thread)
      (matrixObjectIteration p profile initial a b pre thread tile) actual
  cases producer : producerFlag p thread with
  | false =>
    rw [refills] at member
    simp [canonicalRefillObjectEvents,producer] at member
  | true =>
    have threadEq := producer_is_coord_zero p thread producer
    subst thread
    rw [(matrixRefillSource p profile initial a b pre tile).refills] at member
    have active : refillFlag
        (matrixObjectIteration p profile initial a b pre (coord p 0) tile).counter p.slices = true := by
      by_contra no
      have inactive : refillFlag
          (matrixObjectIteration p profile initial a b pre (coord p 0) tile).counter p.slices = false :=
        Bool.eq_false_iff.mpr no
      simp [canonicalRefillObjectEvents,inactive] at member
    have counter := matrix_object_iteration_counter p profile initial a b pre (coord p 0) tile
    have inside : tile.val+2 < p.slices.toNat := by
      have range := (refill_continues_nat _ p.slices (pre_slice_bound p initial a b pre)
        (by rw [counter]; exact tile.isLt)).mp active
      simpa only [counter] using range
    simp only [canonicalRefillObjectEvents,producer,active,Bool.true_and,↓reduceIte,
      List.mem_cons,List.not_mem_nil,or_false] at member
    change event = matrixRefillArrivalEvent p profile initial a b pre tile ∨
      event = matrixRefillCopyEvent p profile initial a b pre tile 0 ∨
      event = matrixRefillCopyEvent p profile initial a b pre tile 1 at member
    rcases member with rfl | rfl | rfl
    · rw [matrix_refill_arrival_is_tile p profile initial a b pre tile inside]
      exact .arrive ⟨tile.val+2,inside⟩
    · rw [matrix_refill_copy_is_tile p profile initial a b pre tile inside 0]
      exact .completeCopy ⟨tile.val+2,inside⟩ 0
    · rw [matrix_refill_copy_is_tile p profile initial a b pre tile inside 1]
      exact .completeCopy ⟨tile.val+2,inside⟩ 1

theorem matrix_thread_object_event_family
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (member : event ∈ objectEvents
      ((matrixObserved p profile initial a b pre).execution.finalState thread).events) :
    MatrixObjectEvent p profile initial a b pre event := by
  rw [(matrix_object_log_spec p profile initial a b pre thread).2.2.2] at member
  rcases List.mem_append.mp member with entryMember | loop
  · exact matrix_entry_object_event_family p profile initial a b pre thread event entryMember
  · obtain ⟨item,itemHere,eventHere⟩ := List.mem_flatMap.mp loop
    obtain ⟨tile,rfl⟩ := matrix_object_item_index p profile initial a b pre thread item itemHere
    change event ∈ matrixWaitEvent p profile initial a b pre thread tile ::
      (matrixObjectIteration p profile initial a b pre thread tile).refills at eventHere
    rcases List.mem_cons.mp eventHere with rfl | refill
    · exact .wait thread tile
    · exact matrix_iteration_refill_event_family p profile initial a b pre thread tile event refill

#print axioms matrix_iteration_refill_event_family
#print axioms matrix_thread_object_event_family
end HopperMatmulParam.Witness
