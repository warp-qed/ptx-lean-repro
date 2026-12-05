import Kernels.AmpereTiledMatmul.WitnessMmaSliceProjectionProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def sourceMmaPoints (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat) : List ProgramPoint:=
  (List.range count).map (fun slice=>⟨(geometry p).threadId thread,85+15*slice,0,0⟩)

theorem source_mma_points_succ (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat) :
    sourceMmaPoints p thread (count+1)=sourceMmaPoints p thread count++
      [⟨(geometry p).threadId thread,85+15*count,0,0⟩] := by
  simp only [sourceMmaPoints,List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem source_mma_points_nodup (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat) :
    (sourceMmaPoints p thread count).Nodup := by
  unfold sourceMmaPoints
  apply (show (List.range count).Nodup from List.nodup_range).map
  intro first second same
  have clock:=congrArg ProgramPoint.instruction same
  change 85+15*first=85+15*second at clock
  omega

theorem source_mma_points_thread (p : Params) (thread : ThreadCoord (geometry p)) (count : Nat)
    (point : ProgramPoint) (member : point∈sourceMmaPoints p thread count) :
    point.thread=(geometry p).threadId thread := by
  obtain ⟨slice,_,rfl⟩:=List.mem_map.mp member
  rfl

/-- Exact source-event multiplicity in every real K prefix. The projection
is used only for this proof; all actual execution events remain unchanged. -/
theorem actual_k_mma_projection (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    ∀ count,count≤p.k.toNat/16 →
      mmaPoints (runState p profile c.thread (chosenOracle p c tail) (75+15*count)).events=
        sourceMmaPoints p c.thread count := by
  intro count
  induction count with
  | zero=>
    intro _
    have runEntry : runState p profile c.thread (chosenOracle p c tail) 75=entry p c.thread:=by
      unfold chosenOracle
      exact actual_entry p profile c.thread _ c.active
    simp only [Nat.mul_zero,Nat.add_zero,runEntry]
    exact mma_points_nil _ (entry_no_mma p c.thread)
  | succ count ih=>
    intro bound
    rw [actual_slice_mma_projection p profile c tail count (by omega),ih (by omega)]
    exact (source_mma_points_succ p c.thread count).symm

theorem actual_full_k_mma_projection (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    mmaPoints (runState p profile c.thread (chosenOracle p c tail) (75+15*(p.k.toNat/16))).events=
      sourceMmaPoints p c.thread (p.k.toNat/16) :=
  actual_k_mma_projection p profile c tail _ le_rfl

#print axioms source_mma_points_nodup
#print axioms actual_k_mma_projection
end AmpereTiledMatmul.Witness
