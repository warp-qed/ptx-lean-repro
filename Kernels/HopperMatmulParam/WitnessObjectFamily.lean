import Kernels.HopperMatmulParam.WitnessMBarrierReuseProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem thread_is_coord (p : Params) (thread : ThreadCoord (geometry p)) :
    coord p thread.localThread.x = thread := by
  apply (geometry p).threadId_injective
  apply warpgroup_lane_identifies_thread
  · exact all_same_warpgroup p _ _
  · exact (coord_lane p thread.localThread.x).trans (warpgroup_lane p thread).symm

theorem producer_is_coord_zero (p : Params) (thread : ThreadCoord (geometry p))
    (producer : producerFlag p thread = true) : thread = coord p 0 := by
  have zero : thread.localThread.x = (0:Fin 128) :=
    Fin.ext ((producer_iff_thread_zero p thread).mp producer)
  exact (thread_is_coord p thread).symm.trans (congrArg (coord p) zero)

inductive MatrixObjectEvent
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    Event SymbolicByte → Prop where
  | initialize (stage : Fin 2) : MatrixObjectEvent p profile initial a b pre (matrixInitEvent p stage)
  | arrive (tile : Fin p.slices.toNat) :
      MatrixObjectEvent p profile initial a b pre (matrixTileArrivalEvent p profile initial a b pre tile)
  | completeCopy (tile : Fin p.slices.toNat) (role : Fin 2) :
      MatrixObjectEvent p profile initial a b pre (matrixTileCopyEvent p profile initial a b pre tile role)
  | wait (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
      MatrixObjectEvent p profile initial a b pre (matrixWaitEvent p profile initial a b pre thread tile)

theorem matrix_entry_object_events_literal (p : Params) :
    matrixEntryObjectEvents p (coord p 0) =
      [matrixInitEvent p 0,matrixInitEvent p 1,
       matrixPrefillArrivalEvent p 0,matrixPrefillCopyEvent p 0 0,matrixPrefillCopyEvent p 0 1,
       matrixPrefillArrivalEvent p 1,matrixPrefillCopyEvent p 1 0,matrixPrefillCopyEvent p 1 1] := rfl

theorem matrix_entry_object_event_family
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (member : event ∈ matrixEntryObjectEvents p thread) :
    MatrixObjectEvent p profile initial a b pre event := by
  cases flag : producerFlag p thread with
  | false => simp [matrixEntryObjectEvents,flag] at member
  | true =>
    have threadEq := producer_is_coord_zero p thread flag
    subst thread
    rw [matrix_entry_object_events_literal] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    let zero : Fin p.slices.toNat := ⟨0,by have lower := pre.atLeastTwoSlices; omega⟩
    let one : Fin p.slices.toNat := ⟨1,by have lower := pre.atLeastTwoSlices; omega⟩
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .initialize 0
    · exact .initialize 1
    · exact .arrive zero
    · exact .completeCopy zero 0
    · exact .completeCopy zero 1
    · exact .arrive one
    · exact .completeCopy one 0
    · exact .completeCopy one 1

theorem matrix_object_item_index
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (item : ObjectIteration)
    (member : item ∈ matrixObjectLog p profile initial a b pre thread) :
    ∃ tile : Fin p.slices.toNat, item = matrixObjectIteration p profile initial a b pre thread tile := by
  obtain ⟨index,here⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp here
  have size := (matrix_object_log_spec p profile initial a b pre thread).2.1
  let tile : Fin p.slices.toNat := ⟨index,by rw [←size]; exact bound⟩
  exact ⟨tile,value.symm⟩

theorem matrix_refill_arrival_is_tile
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (inside : tile.val+2 < p.slices.toNat) :
    matrixRefillArrivalEvent p profile initial a b pre tile =
      matrixTileArrivalEvent p profile initial a b pre ⟨tile.val+2,inside⟩ := by
  have later : ¬ (tile.val+2 < 2) := by omega
  have source : refillSourceIndex p ⟨tile.val+2,inside⟩ later = tile :=
    Fin.ext (by dsimp only [refillSourceIndex]; omega)
  simp only [matrixTileArrivalEvent,later,↓reduceDIte,source]

theorem matrix_refill_copy_is_tile
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (inside : tile.val+2 < p.slices.toNat) (role : Fin 2) :
    matrixRefillCopyEvent p profile initial a b pre tile role =
      matrixTileCopyEvent p profile initial a b pre ⟨tile.val+2,inside⟩ role := by
  have later : ¬ (tile.val+2 < 2) := by omega
  have source : refillSourceIndex p ⟨tile.val+2,inside⟩ later = tile :=
    Fin.ext (by dsimp only [refillSourceIndex]; omega)
  simp only [matrixTileCopyEvent,later,↓reduceDIte,source]

#print axioms matrix_entry_object_event_family
#print axioms matrix_object_item_index
#print axioms matrix_refill_arrival_is_tile
end HopperMatmulParam.Witness
