import Kernels.HopperMatmulParam.WitnessWgmmaMatchingProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_wgmma_actual_source
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? id = some (point,⟨n,record⟩)) :
    ∃ thread : ThreadCoord (geometry p), ∃ tile : Fin p.slices.toNat,
      (matrixWgmmaSequence p profile initial a b pre w thread).id tile = id ∧
      (matrixWgmmaSequence p profile initial a b pre w thread).point tile = point := by
  obtain ⟨thread,owner,member⟩ := graph_wgmma_point_in_source_thread p profile initial a b pre
    (matrixObserved p profile initial a b pre) w (matrix_observed_complete p profile initial a b pre)
    id point n record found
  obtain ⟨tile,equal⟩ := (matrixWgmmaSequence p profile initial a b pre w thread).covers
    id point n record found owner
  have selected := (matrixWgmmaSequence p profile initial a b pre w thread).found tile
  rw [equal] at selected
  exact ⟨thread,tile,equal,congrArg Prod.fst (Option.some.inj (selected.symm.trans found))⟩

theorem matrix_wgmma_unique_generation
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (first last : Nat) (left right : ProgramPoint)
    (n m : WgmmaN) (lr : WgmmaIssueRecord n) (rr : WgmmaIssueRecord m)
    (lh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? first = some (left,⟨n,lr⟩))
    (rh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? last = some (right,⟨m,rr⟩))
    (owners : left.thread = right.thread)
    (same : (matrixWgmmaMatching p profile initial a b pre w).generation first =
      (matrixWgmmaMatching p profile initial a b pre w).generation last) : first = last := by
  obtain ⟨lt,li,le,lp⟩ := matrix_wgmma_actual_source p profile initial a b pre w first left n lr lh
  obtain ⟨rt,ri,re,rp⟩ := matrix_wgmma_actual_source p profile initial a b pre w last right m rr rh
  have leftOwner := (matrixWgmmaSequence p profile initial a b pre w lt).owner li
  have rightOwner := (matrixWgmmaSequence p profile initial a b pre w rt).owner ri
  rw [lp] at leftOwner
  rw [rp] at rightOwner
  have threads := (geometry p).threadId_injective (leftOwner.symm.trans (owners.trans rightOwner))
  subst rt
  rw [←le,←re,matrix_wgmma_generation_at,matrix_wgmma_generation_at] at same
  have tiles : li = ri := Fin.ext same
  exact le.symm.trans ((congrArg (matrixWgmmaSequence p profile initial a b pre w lt).id tiles).trans re)

theorem matrix_wgmma_generation_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (first last : Nat) (left right : ProgramPoint)
    (n m : WgmmaN) (lr : WgmmaIssueRecord n) (rr : WgmmaIssueRecord m)
    (lh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? first = some (left,⟨n,lr⟩))
    (rh : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? last = some (right,⟨m,rr⟩))
    (before : (w.graph (matrixObserved p profile initial a b pre)).po first last) :
    (matrixWgmmaMatching p profile initial a b pre w).generation first <
      (matrixWgmmaMatching p profile initial a b pre w).generation last := by
  obtain ⟨lt,li,le,lp⟩ := matrix_wgmma_actual_source p profile initial a b pre w first left n lr lh
  obtain ⟨rt,ri,re,rp⟩ := matrix_wgmma_actual_source p profile initial a b pre w last right m rr rh
  have lpoint := (w.graph (matrixObserved p profile initial a b pre)).program_point_of_event first _ left
    ((w.graph (matrixObserved p profile initial a b pre)).event_of_wgmma_issue first left n lr lh) rfl
  have rpoint := (w.graph (matrixObserved p profile initial a b pre)).program_point_of_event last _ right
    ((w.graph (matrixObserved p profile initial a b pre)).event_of_wgmma_issue last right m rr rh) rfl
  obtain ⟨actualLeft,actualRight,pl,pr,ordered⟩ := before
  have leftEq := Option.some.inj (pl.symm.trans lpoint)
  have rightEq := Option.some.inj (pr.symm.trans rpoint)
  subst actualLeft
  subst actualRight
  have owners := ordered.1
  have leftOwner := (matrixWgmmaSequence p profile initial a b pre w lt).owner li
  have rightOwner := (matrixWgmmaSequence p profile initial a b pre w rt).owner ri
  rw [lp] at leftOwner
  rw [rp] at rightOwner
  have threads := (geometry p).threadId_injective (leftOwner.symm.trans (owners.trans rightOwner))
  subst rt
  obtain ⟨lc,lk,lmem,lrank,lmeta⟩ := matrix_wgmma_sequence_meta p profile initial a b pre w lt li
  obtain ⟨rc,rk,rmem,rrank,rmeta⟩ := matrix_wgmma_sequence_meta p profile initial a b pre w lt ri
  have lphase : left.phase = 0 := by rw [←lp,lmeta]; rfl
  have rphase : right.phase = 0 := by rw [←rp,rmeta]; rfl
  have clocks : left.instruction < right.instruction := by
    have h := ordered.2
    rw [lphase,rphase] at h
    omega
  have tiles : li < ri := by
    by_contra no
    have reverse := (matrixWgmmaSequence p profile initial a b pre w lt).ordered.monotone
      (show ri ≤ li by exact le_of_not_gt no)
    rw [lp,rp] at reverse
    omega
  rw [←le,←re,matrix_wgmma_generation_at,matrix_wgmma_generation_at]
  exact tiles

#print axioms matrix_wgmma_actual_source
#print axioms matrix_wgmma_unique_generation
#print axioms matrix_wgmma_generation_order
end HopperMatmulParam.Witness
