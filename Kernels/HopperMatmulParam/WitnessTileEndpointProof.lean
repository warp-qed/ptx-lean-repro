import Kernels.HopperMatmulParam.WitnessRefillEndpointProof
import Kernels.HopperMatmulParam.WitnessPhaseSerializationProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def tileStage (tile : Nat) : Fin 2:=⟨tile%2,Nat.mod_lt _ (by decide)⟩

def refillSourceIndex (p : Params) (tile : Fin p.slices.toNat) (later : ¬tile.val<2) :
    Fin p.slices.toNat :=⟨tile.val-2,by have bound:=tile.isLt;omega⟩

theorem refill_source_stage
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (later : ¬tile.val<2) :
    matrixRefillStage p profile initial a b pre (refillSourceIndex p tile later)=tileStage tile.val := by
  apply Fin.ext
  change (matrixObjectIteration p profile initial a b pre (coord p 0)
    (refillSourceIndex p tile later)).counter.toNat%2=tile.val%2
  rw [matrix_object_iteration_counter]
  change (tile.val-2)%2=tile.val%2
  omega

noncomputable def matrixTileArrivalEvent
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) : Event SymbolicByte :=
  if first : tile.val<2 then matrixPrefillArrivalEvent p ⟨tile.val,first⟩
  else matrixRefillArrivalEvent p profile initial a b pre (refillSourceIndex p tile first)

noncomputable def matrixTileCopyEvent
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (role : Fin 2) : Event SymbolicByte :=
  if first : tile.val<2 then matrixPrefillCopyEvent p ⟨tile.val,first⟩ role
  else matrixRefillCopyEvent p profile initial a b pre (refillSourceIndex p tile first) role

theorem matrix_tile_arrival_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) :
    matrixTileArrivalEvent p profile initial a b pre tile∈
      (matrixObserved p profile initial a b pre).events := by
  unfold matrixTileArrivalEvent
  split_ifs with first
  · exact matrix_prefill_arrival_event_mem p profile initial a b pre _
  · apply matrix_refill_arrival_event_mem p profile initial a b pre
    change tile.val-2+2<p.slices.toNat
    have bound:=tile.isLt
    omega

theorem matrix_tile_copy_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (role : Fin 2) :
    matrixTileCopyEvent p profile initial a b pre tile role∈
      (matrixObserved p profile initial a b pre).events := by
  unfold matrixTileCopyEvent
  split_ifs with first
  · exact matrix_prefill_copy_event_mem p profile initial a b pre _ role
  · apply matrix_refill_copy_event_mem p profile initial a b pre
    change tile.val-2+2<p.slices.toNat
    have bound:=tile.isLt
    omega

theorem matrix_tile_arrival_kind
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) :
    (matrixTileArrivalEvent p profile initial a b pre tile).kind=
      .mbarrier ⟨objectAddress p (coord p 0) (tileStage tile.val),.release,.cta,
        .update (.arrive 1 false 2304 false) none⟩ := by
  unfold matrixTileArrivalEvent
  split_ifs with first
  · have stageEq : (⟨tile.val,first⟩ : Fin 2)=tileStage tile.val :=
      Fin.ext (Nat.mod_eq_of_lt first).symm
    change (expectObjectAt p (coord p 0) ⟨tile.val,first⟩ _).kind=_
    rw [stageEq]
    rfl
  · change (expectObjectAt p (coord p 0)
      (matrixRefillStage p profile initial a b pre (refillSourceIndex p tile first)) _).kind=_
    rw [refill_source_stage]
    rfl

theorem matrix_tile_copy_kind
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (role : Fin 2) :
    (matrixTileCopyEvent p profile initial a b pre tile role).kind=
      .mbarrier ⟨objectAddress p (coord p 0) (tileStage tile.val),.release,.cluster,
        .update (.completeTx (inputMap p role).transferBytes) none⟩ := by
  unfold matrixTileCopyEvent
  split_ifs with first
  · have stageEq : (⟨tile.val,first⟩ : Fin 2)=tileStage tile.val :=
      Fin.ext (Nat.mod_eq_of_lt first).symm
    change (copyObjectEvent p (coord p 0) _ (inputMap p role)
      (objectAddress p (coord p 0) ⟨tile.val,first⟩)).kind=_
    rw [stageEq]
    rfl
  · change (copyObjectEvent p (coord p 0) _ (inputMap p role)
      (objectAddress p (coord p 0)
        (matrixRefillStage p profile initial a b pre (refillSourceIndex p tile first)))).kind=_
    rw [refill_source_stage]
    rfl

theorem matrix_wait_stage
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    stageIndex (matrixObjectIteration p profile initial a b pre thread tile).counter=tileStage tile.val := by
  apply Fin.ext
  change (matrixObjectIteration p profile initial a b pre thread tile).counter.toNat%2=tile.val%2
  rw [matrix_object_iteration_counter]

theorem matrix_wait_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    phaseWord (matrixObjectIteration p profile initial a b pre thread tile).counter=
      BitVec.ofNat 32 ((tile.val/2)%2) := by
  apply BitVec.eq_of_toNat_eq
  rw [phase_word_nat,matrix_object_iteration_counter]
  have bound : (tile.val/2)%2<2^32:=by have h:=Nat.mod_lt (tile.val/2) (by decide : 0<2);omega
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem matrix_wait_kind
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    (matrixWaitEvent p profile initial a b pre thread tile).kind=
      .mbarrier ⟨objectAddress p thread (tileStage tile.val),.acquire,.cta,
        .wait (phaseWait (tile.val/2))⟩ := by
  simp only [matrixWaitEvent,matrix_wait_stage,matrix_wait_phase,phaseWait]

#print axioms matrix_tile_arrival_event_mem
#print axioms matrix_tile_copy_event_mem
#print axioms matrix_tile_arrival_kind
#print axioms matrix_tile_copy_kind
#print axioms matrix_wait_kind
end HopperMatmulParam.Witness
