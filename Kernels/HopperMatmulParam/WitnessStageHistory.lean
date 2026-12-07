import Kernels.HopperMatmulParam.WitnessTileEndpointProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def stageTileCount (p : Params) (stage : Fin 2) : Nat :=
  (p.slices.toNat+1-stage.val)/2

def stageTile (p : Params) (stage : Fin 2) (phase : Fin (stageTileCount p stage)) :
    Fin p.slices.toNat := ⟨2*phase.val+stage.val,by
  have bound:=phase.isLt
  have stageBound:=stage.isLt
  dsimp only [stageTileCount] at bound
  omega⟩

theorem stage_tile_stage (p : Params) (stage : Fin 2) (phase : Fin (stageTileCount p stage)) :
    tileStage (stageTile p stage phase).val=stage := by
  apply Fin.ext
  change (2*phase.val+stage.val)%2=stage.val
  have bound:=stage.isLt
  omega

theorem stage_tile_phase (p : Params) (stage : Fin 2) (phase : Fin (stageTileCount p stage)) :
    (stageTile p stage phase).val/2=phase.val := by
  change (2*phase.val+stage.val)/2=phase.val
  have bound:=stage.isLt
  omega

theorem stage_tile_covers (p : Params) (stage : Fin 2) (tile : Fin p.slices.toNat)
    (same : tileStage tile.val=stage) :
    ∃ phase : Fin (stageTileCount p stage),stageTile p stage phase=tile := by
  have parity:=congrArg Fin.val same
  change tile.val%2=stage.val at parity
  have tileBound:=tile.isLt
  have stageBound:=stage.isLt
  have phaseBound : tile.val/2<stageTileCount p stage := by dsimp only [stageTileCount];omega
  exact ⟨⟨tile.val/2,phaseBound⟩,Fin.ext (by change 2*(tile.val/2)+stage.val=tile.val;omega)⟩

noncomputable def matrixInitId
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) : Nat :=
  matrixEventId p profile initial a b pre (matrixInitEvent p stage)

noncomputable def matrixTileArrivalId
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) : Nat :=
  matrixEventId p profile initial a b pre (matrixTileArrivalEvent p profile initial a b pre tile)

noncomputable def matrixTileCopyId
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (role : Fin 2) : Nat :=
  matrixEventId p profile initial a b pre (matrixTileCopyEvent p profile initial a b pre tile role)

/-- One chosen opaque-object phase: actual expect/arrive, actual A/B
complete-tx, then the actual wait of EACH launched lane. This is a concrete
existential choice, not a scheduler restriction on universal correctness. -/
noncomputable def matrixStagePhaseIds
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) (phase : Fin (stageTileCount p stage)) : List Nat :=
  let tile:=stageTile p stage phase
  [matrixTileArrivalId p profile initial a b pre tile,
   matrixTileCopyId p profile initial a b pre tile 0,
   matrixTileCopyId p profile initial a b pre tile 1]++
    (List.finRange 128).map (fun lane=>matrixWaitId p profile initial a b pre (coord p lane) tile)

theorem matrix_stage_phase_length
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) (phase : Fin (stageTileCount p stage)) :
    (matrixStagePhaseIds p profile initial a b pre stage phase).length=131 := by
  simp [matrixStagePhaseIds]

noncomputable def matrixStageHistory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) : List Nat :=
  [matrixInitId p profile initial a b pre stage]++
    (List.finRange (stageTileCount p stage)).flatMap
      (fun phase=>matrixStagePhaseIds p profile initial a b pre stage phase)

theorem matrix_stage_history_length
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) :
    (matrixStageHistory p profile initial a b pre stage).length=
      1+131*stageTileCount p stage := by
  have flattened (phases : List (Fin (stageTileCount p stage))) :
      (phases.flatMap (fun phase=>matrixStagePhaseIds p profile initial a b pre stage phase)).length=
        131*phases.length := by
    induction phases with
    | nil=>simp
    | cons phase tail ih=>
      simp only [List.flatMap_cons,List.length_append,matrix_stage_phase_length,ih,List.length_cons]
      omega
  simp only [matrixStageHistory,List.length_append,List.length_singleton,flattened,List.length_finRange]

/-- State table for that chosen history. Common lifecycle semantics still
check every transition; the table itself proves no protocol or Consistent. -/
def matrixStageState (index : Nat) : MBarrierLife :=
  if index=0 then .initial else
    let phase:=(index-1)/131
    let slot:=(index-1)%131
    if slot=0 then phaseLife phase 1 0
    else if slot=1 then phaseLife phase 0 2304
    else if slot=2 then phaseLife phase 0 256
    else phaseLife (phase+1) 1 0

theorem matrix_stage_state_at (phase : Nat) (slot : Fin 131) :
    matrixStageState (1+131*phase+slot.val)=
      if slot.val=0 then phaseLife phase 1 0
      else if slot.val=1 then phaseLife phase 0 2304
      else if slot.val=2 then phaseLife phase 0 256
      else phaseLife (phase+1) 1 0 := by
  have bound:=slot.isLt
  have positive : 1+131*phase+slot.val≠0:=by omega
  have subtract : 1+131*phase+slot.val-1=131*phase+slot.val:=by omega
  have quotient : (131*phase+slot.val)/131=phase:=by omega
  have remainder : (131*phase+slot.val)%131=slot.val:=by omega
  simp only [matrixStageState,positive,↓reduceIte,subtract,quotient,remainder]

#print axioms stage_tile_covers
#print axioms matrix_stage_history_length
#print axioms matrix_stage_state_at
end HopperMatmulParam.Witness
