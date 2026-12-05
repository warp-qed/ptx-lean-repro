import Kernels.AmpereTiledMatmul.SliceCopyClassesProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The actual classified copy footprint is fully mapped into its owning
CTA's shared allocation; no source/byte lookup is postulated. -/
theorem classified_shared_copy_byte_resolved (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (isB : Bool) (instruction : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (classified : SharedCopyWriteAt p thread isB instruction event access)
    (i : Fin access.footprint.size) :
    (memory p).layout (access.footprint.byteAt i)=some
      ⟨4+((geometry p).threadId thread).cta.block,access.footprint.base.toNat+i.val⟩ := by
  have base:=classified_copy_base_toNat p thread hw isB instruction event access classified
  have width:=classified.2.2.2.1
  have indexBound:=i.isLt
  have laneBound:=((geometry p).threadId thread).lane.isLt
  have rankBound:=warp_rank_lt p thread
  have within : (access.footprint.byteAt i).offset.toNat<768*p.warps:=by
    rw [Footprint.at_toNat,base]
    cases isB <;> simp only [Bool.false_eq_true,reduceIte] at width ⊢ <;> omega
  have cluster : ((geometry p).threadId thread).cta.cluster.cluster=((geometry p).threadId thread).cta.block:=
    (thread_id_cta_cluster p thread).trans (thread_id_cta_block p thread).symm
  have blockBound : ((geometry p).threadId thread).cta.block<p.grid.toNat:=by
    rw [thread_id_cta_block]
    exact thread.block.x.isLt
  have shared : (access.footprint.byteAt i).space=.shared ((geometry p).threadId thread).cta:=classified.2.2.1
  simp only [memory,shared]
  rw [if_pos ⟨rfl,rfl,cluster,blockBound,within⟩]
  rw [Footprint.at_toNat]

#print axioms classified_shared_copy_byte_resolved
end AmpereTiledMatmul.Verification
