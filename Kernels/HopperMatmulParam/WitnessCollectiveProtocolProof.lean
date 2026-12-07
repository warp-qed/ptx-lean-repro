import Kernels.HopperMatmulParam.WitnessCollectiveSourceProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

noncomputable def matrixEntryControlGroup
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) : WgmmaControlGroup where
  id lane := matrixEntryCollectiveId p profile initial a b pre (coord p lane)
  point lane := ⟨(geometry p).threadId (coord p lane),prefillSteps p (coord p lane)+6,0,0⟩
  record _ := ⟨23,.fence⟩

noncomputable def matrixLoopControlGroup
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (slot : Fin 2) : WgmmaControlGroup where
  id lane := matrixLoopCollectiveId p profile initial a b pre (coord p lane) tile slot
  point lane := ⟨(geometry p).threadId (coord p lane),
    matrixCollectiveClock p profile initial a b pre (coord p lane) tile+slot.val,0,0⟩
  record _ := ⟨40+slot.val,if slot.val = 0 then .commit else .wait 0⟩

theorem matrix_control_groups_complete
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : WgmmaControlRecord)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? id = some (point,record)) :
    ∃ group, (w.graph (matrixObserved p profile initial a b pre)).validWgmmaControlGroup
      (matrixCollectiveMatching p profile initial a b pre) id point record group ∧
      ∀ lane, (group.point lane).thread ∈ (geometry p).threads := by
  have source := matrix_collective_actual_source p profile initial a b pre w id point record found
  cases source with
  | entry thread =>
    refine ⟨matrixEntryControlGroup p profile initial a b pre,?_,?_⟩
    · intro lane
      refine ⟨matrix_entry_collective_record p profile initial a b pre w (coord p lane),
        all_same_warpgroup p _ _,coord_lane p lane,?_,rfl,rfl⟩
      change (matrixCollectiveMatching p profile initial a b pre).generation
        (matrixEntryCollectiveId p profile initial a b pre (coord p lane)) = _
      rw [matrix_entry_collective_generation p profile initial a b pre w,
        matrix_entry_collective_generation p profile initial a b pre w]
    · intro lane
      exact all_participants_launched p lane
  | loop thread tile slot =>
    refine ⟨matrixLoopControlGroup p profile initial a b pre tile slot,?_,?_⟩
    · intro lane
      refine ⟨matrix_loop_collective_record p profile initial a b pre w (coord p lane) tile slot,
        all_same_warpgroup p _ _,coord_lane p lane,?_,rfl,rfl⟩
      change (matrixCollectiveMatching p profile initial a b pre).generation
        (matrixLoopCollectiveId p profile initial a b pre (coord p lane) tile slot) = _
      rw [matrix_loop_collective_generation p profile initial a b pre w,
        matrix_loop_collective_generation p profile initial a b pre w]
    · intro lane
      exact all_participants_launched p lane

theorem matrix_control_groups_unique
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (first last : Nat) (left right : ProgramPoint)
    (lr rr : WgmmaControlRecord)
    (lh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? first = some (left,lr))
    (rh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? last = some (right,rr))
    (owners : left.thread = right.thread)
    (same : (matrixCollectiveMatching p profile initial a b pre).generation first =
      (matrixCollectiveMatching p profile initial a b pre).generation last) : first = last := by
  have leftSource := matrix_collective_actual_source p profile initial a b pre w first left lr lh
  have rightSource := matrix_collective_actual_source p profile initial a b pre w last right rr rh
  cases leftSource with
  | entry firstThread =>
    cases rightSource with
    | entry lastThread =>
      have threads := (geometry p).threadId_injective owners
      subst lastThread
      rfl
    | loop lastThread tile slot =>
      rw [matrix_entry_collective_generation p profile initial a b pre w,
        matrix_loop_collective_generation p profile initial a b pre w] at same
      omega
  | loop firstThread firstTile firstSlot =>
    cases rightSource with
    | entry lastThread =>
      rw [matrix_entry_collective_generation p profile initial a b pre w,
        matrix_loop_collective_generation p profile initial a b pre w] at same
      omega
    | loop lastThread lastTile lastSlot =>
      have threads := (geometry p).threadId_injective owners
      subst lastThread
      rw [matrix_loop_collective_generation p profile initial a b pre w,
        matrix_loop_collective_generation p profile initial a b pre w] at same
      have fb := firstSlot.isLt
      have lb := lastSlot.isLt
      have tiles : firstTile = lastTile := Fin.ext (by omega)
      have slots : firstSlot = lastSlot := Fin.ext (by omega)
      rw [tiles,slots]

theorem matrix_control_po_points
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (first last : Nat) (left right : ProgramPoint)
    (lr rr : WgmmaControlRecord)
    (lh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? first = some (left,lr))
    (rh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? last = some (right,rr))
    (before : (w.graph (matrixObserved p profile initial a b pre)).po first last) :
    left.before right := by
  let g := w.graph (matrixObserved p profile initial a b pre)
  have lp := g.program_point_of_event first _ left
    (matrix_collective_record_here p profile initial a b pre w first left lr lh) rfl
  have rp := g.program_point_of_event last _ right
    (matrix_collective_record_here p profile initial a b pre w last right rr rh) rfl
  obtain ⟨x,y,hx,hy,ordered⟩ := before
  have equalLeft := Option.some.inj (hx.symm.trans lp)
  have equalRight := Option.some.inj (hy.symm.trans rp)
  simpa only [equalLeft,equalRight] using ordered

theorem matrix_control_generation_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (first last : Nat) (left right : ProgramPoint)
    (lr rr : WgmmaControlRecord)
    (lh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? first = some (left,lr))
    (rh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaControl? last = some (right,rr))
    (before : (w.graph (matrixObserved p profile initial a b pre)).po first last) :
    (matrixCollectiveMatching p profile initial a b pre).generation first <
      (matrixCollectiveMatching p profile initial a b pre).generation last := by
  have ordered := matrix_control_po_points p profile initial a b pre w first last left right lr rr lh rh before
  have leftSource := matrix_collective_actual_source p profile initial a b pre w first left lr lh
  have rightSource := matrix_collective_actual_source p profile initial a b pre w last right rr rh
  cases leftSource with
  | entry firstThread =>
    cases rightSource with
    | entry lastThread =>
      have threads := (geometry p).threadId_injective ordered.1
      subst lastThread
      exact False.elim (ProgramPoint.before_irreflexive _ ordered)
    | loop lastThread tile slot =>
      rw [matrix_entry_collective_generation p profile initial a b pre w,
        matrix_loop_collective_generation p profile initial a b pre w]
      omega
  | loop firstThread firstTile firstSlot =>
    cases rightSource with
    | entry lastThread =>
      have threads := (geometry p).threadId_injective ordered.1
      subst lastThread
      have lower := matrix_collective_clock_lower p profile initial a b pre firstThread firstTile
      have bad := ordered.2
      dsimp only at bad
      omega
    | loop lastThread lastTile lastSlot =>
      have threads := (geometry p).threadId_injective ordered.1
      subst lastThread
      rw [matrix_loop_collective_generation p profile initial a b pre w,
        matrix_loop_collective_generation p profile initial a b pre w]
      have fb := firstSlot.isLt
      have lb := lastSlot.isLt
      have clocks := ordered.2
      dsimp only at clocks
      by_cases tiles : firstTile < lastTile
      · have values : firstTile.val < lastTile.val := tiles
        omega
      · by_cases equal : firstTile = lastTile
        · subst lastTile
          omega
        · have reverse : lastTile < firstTile := by
            change lastTile.val < firstTile.val
            have different : firstTile.val ≠ lastTile.val := fun same => equal (Fin.ext same)
            change ¬ firstTile.val < lastTile.val at tiles
            omega
          have spaced := matrix_collective_clock_spaced p profile initial a b pre firstThread lastTile firstTile reverse
          omega

theorem matrix_wgmma_control_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) :
    (w.graph (matrixObserved p profile initial a b pre)).WgmmaControlProtocol (geometry p)
      (matrixCollectiveMatching p profile initial a b pre) :=
  ⟨matrix_control_groups_complete p profile initial a b pre w,
    matrix_control_groups_unique p profile initial a b pre w,
    matrix_control_generation_order p profile initial a b pre w⟩

#print axioms matrix_wgmma_control_protocol
end HopperMatmulParam.Witness
