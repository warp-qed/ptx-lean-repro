import Kernels.AmpereTiledMatmul.WitnessMmaSliceInventoryProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem entry_no_mma (p : Params) (thread : ThreadCoord (geometry p)) :
    NoMmaEvents p thread (entry p thread) := by
  let s6:=start p thread
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  exact no_mma_events_eq p thread _ _
    (parameter_prefix_no_mma p thread (answers p) 6 (by decide))
    (shared.trans (copies.trans tile))

/-- Reverse MMA source inventory through the entire actual constructed K
history. It is independent of graph matching or Consistent. -/
theorem actual_k_mma_points (p : Params) (profile : MachineProfile) (c : ActiveInput p) (tail : Oracle) :
    ∀ count,count≤p.k.toNat/16 →
      MmaPointsIn p c.thread 75 count
        (runState p profile c.thread (chosenOracle p c tail) (75+15*count)) := by
  intro count
  induction count with
  | zero=>
    intro _ event point record member origin kind
    have runEntry : runState p profile c.thread (chosenOracle p c tail) 75=entry p c.thread:=by
      unfold chosenOracle
      exact actual_entry p profile c.thread _ c.active
    simp only [Nat.mul_zero,Nat.add_zero] at member
    rw [runEntry] at member
    exact False.elim (entry_no_mma p c.thread event record member kind)
  | succ count ih=>
    intro bound event point record member origin kind
    have classified:=actual_slice_new_mma p profile c tail count (by omega)
      event point record member origin kind
    rcases classified with old | fresh
    · obtain ⟨slice,earlier,pointEq⟩:=ih (by omega) event point record old origin kind
      exact ⟨slice,by omega,pointEq⟩
    · refine ⟨count,by omega,?_⟩
      have clock : 85+15*count=75+15*count+10:=by omega
      simpa only [clock] using fresh

theorem actual_full_k_mma_points (p : Params) (profile : MachineProfile) (c : ActiveInput p) (tail : Oracle) :
    MmaPointsIn p c.thread 75 (p.k.toNat/16)
      (runState p profile c.thread (chosenOracle p c tail) (75+15*(p.k.toNat/16))) :=
  actual_k_mma_points p profile c tail _ le_rfl

#print axioms entry_no_mma
#print axioms actual_k_mma_points
#print axioms actual_full_k_mma_points
end AmpereTiledMatmul.Witness
