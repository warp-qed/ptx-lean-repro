import Mathlib.Data.List.Nodup
import Kernels.HopperMatmulParam.SourceCopyGenerationProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000

theorem source_copy_canonical_keys_nodup (tiles : List Nat) (unique : tiles.Nodup) :
    (tiles.flatMap (fun tile=>[(tile,(0:Fin 2)),(tile,(1:Fin 2))])).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro tile member
    simp
  · apply unique.imp
    intro first last different
    apply List.disjoint_left.mpr
    intro key left right
    have firstTile : key.1=first := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at left
      rcases left with rfl | rfl <;> rfl
    have lastTile : key.1=last := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at right
      rcases right with rfl | rfl <;> rfl
    exact different (firstTile.symm.trans lastTile)

/-- Tile and role identify one actual source issue clock, rather than an
arbitrary event with a matching parity or byte count. -/
theorem source_copy_site_eq_of_key
    (p : Params) (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32)
    (log : List SourceIteration) (trace : SourceIterationTrace tripCount 0 log)
    (positive : 2 ≤ tripCount.toNat) (range : tripCount.toNat ≤ 2^27)
    (first last : SourceCopySite)
    (left : first∈generationCopySiteLog p thread tripCount log)
    (right : last∈generationCopySiteLog p thread tripCount log)
    (equal : (first.1,first.2.1)=(last.1,last.2.1)) : first=last := by
  have keys:=generation_copy_site_keys p thread tripCount log trace positive range
  have unique : ((generationCopySiteLog p thread tripCount log).map
      (fun site=>(site.1,site.2.1))).Nodup := by
    rw [keys]
    exact source_copy_canonical_keys_nodup _ (List.nodup_range' 1 (by decide))
  exact List.inj_on_of_nodup_map unique left right equal

#print axioms source_copy_canonical_keys_nodup
#print axioms source_copy_site_eq_of_key
end HopperMatmulParam
