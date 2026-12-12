import Kernels.AmpereTiledMatmul.NativeMatrixRowFrameProof
import Kernels.AmpereTiledMatmul.SharedCopyLayoutProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Every actual byte in an old shared span resolves to its original CTA
allocation. This is a layout fact,not an assumed Oracle answer or graph. -/
theorem shared_footprint_resolved (p : Params) (thread : ThreadCoord (geometry p))
    (footprint : Footprint) (space : footprint.space=.shared ((geometry p).threadId thread).cta)
    (inside : footprint.base.toNat+footprint.size≤768*p.warps) (index : Fin footprint.size) :
    (memory p).layout (footprint.byteAt index)=some
      ⟨4+((geometry p).threadId thread).cta.block,footprint.base.toNat+index.val⟩ := by
  have within : (footprint.byteAt index).offset.toNat<768*p.warps := by
    rw [Footprint.at_toNat]
    have :=index.isLt
    omega
  have cluster : ((geometry p).threadId thread).cta.cluster.cluster=((geometry p).threadId thread).cta.block :=
    (thread_id_cta_cluster p thread).trans (thread_id_cta_block p thread).symm
  have blockBound : ((geometry p).threadId thread).cta.block<p.grid.toNat := by
    rw [thread_id_cta_block]
    exact thread.block.x.isLt
  have actualSpace : (footprint.byteAt index).space=.shared ((geometry p).threadId thread).cta := space
  simp only [memory,actualSpace]
  rw [ite_eq_left ⟨rfl,rfl,cluster,blockBound,within⟩,Footprint.at_toNat]

/-- A selected 2B half-element remains within the actual supplier's old
row. B's x2 supplier obligation is retained explicitly;the protocol's actual
selected lane will discharge it,not an additional Kernel Pre condition. -/
theorem supplied_row_inside (p : Params) (supplier : ThreadCoord (geometry p))
    (warps : p.warps≤32) (isB : Bool)
    (provided : isB=true → ((geometry p).threadId supplier).lane.val<16) (column : Fin 8) :
    let row:=if isB then actualSharedBRow p supplier else actualSharedARow p supplier
    (row.offset+BitVec.ofNat 64 (2*column.val)).toNat+2≤768*p.warps := by
  have warpBound := warp_rank_lt p supplier
  have columnBound := column.isLt
  cases isB with
  | false =>
    simp only [Bool.false_eq_true,reduceIte]
    have rowBound := (lane_shared_offsets ((geometry p).threadId supplier).lane).2.2.2.1
    have rowValue : (actualSharedARow p supplier).offset.toNat=
        warpRank p supplier*768+2*aRowOffset ((geometry p).threadId supplier).lane := by
      change (AddressWidth.b32.truncate ((sharedARow p supplier).setWidth 64)).toNat=_
      rw [shared_pointer_truncate_toNat]
      exact shared_a_row_value p supplier warps
    rw [BitVec.toNat_add,rowValue,BitVec.toNat_ofNat]
    have small : 2*column.val<2^64 := by omega
    have whole : warpRank p supplier*768+2*aRowOffset ((geometry p).threadId supplier).lane+2*column.val<2^64 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt whole]
    omega
  | true =>
    simp only [reduceIte]
    have supplied := provided rfl
    have rowBound := ((lane_shared_offsets ((geometry p).threadId supplier).lane).2.2.2.2 supplied).2
    have rowValue : (actualSharedBRow p supplier).offset.toNat=
        warpRank p supplier*768+512+2*bRowOffset ((geometry p).threadId supplier).lane := by
      change (AddressWidth.b32.truncate ((sharedBRow p supplier).setWidth 64)).toNat=_
      rw [shared_pointer_truncate_toNat]
      exact shared_b_supplied_row_value p supplier warps supplied
    rw [BitVec.toNat_add,rowValue,BitVec.toNat_ofNat]
    have small : 2*column.val<2^64 := by omega
    have whole : warpRank p supplier*768+512+2*bRowOffset ((geometry p).threadId supplier).lane+2*column.val<2^64 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt whole]
    omega

/-- Apply actual selected-row identity to the ENTIRE scalar footprint.
Physical mapping is proved bytewise even with unrelated extra allocations. -/
theorem matrix_source_original_coverage (p : Params)
    (reader supplier : ThreadCoord (geometry p)) (warps : p.warps≤32)
    (sameCTA : ((geometry p).threadId supplier).cta=((geometry p).threadId reader).cta)
    (isB : Bool) (provided : isB=true → ((geometry p).threadId supplier).lane.val<16)
    (column : Fin 8) (access : MemoryAccess SymbolicByte)
    (size : access.footprint.size=2)
    (source : (⟨access.footprint.space,access.footprint.base⟩ : ByteAddress)=
      (let row:=if isB then actualSharedBRow p supplier else actualSharedARow p supplier
       ⟨row.space,row.offset+BitVec.ofNat 64 (2*column.val)⟩)) :
    ∀ index,((memory p).layout (access.footprint.byteAt index)).isSome=true := by
  have location := congrArg ByteAddress.offset source
  change access.footprint.base=
    (if isB then actualSharedBRow p supplier else actualSharedARow p supplier).offset+
      BitVec.ofNat 64 (2*column.val) at location
  have owner := congrArg ByteAddress.space source
  have span := supplied_row_inside p supplier warps isB provided column
  have inside : access.footprint.base.toNat+access.footprint.size≤768*p.warps := by
    rw [size,location]
    exact span
  have space : access.footprint.space=.shared ((geometry p).threadId reader).cta := by
    simpa only [actualSharedARow,actualSharedBRow,sameCTA,apply_ite ByteAddress.space,ite_self] using owner
  intro index
  rw [shared_footprint_resolved p reader access.footprint space inside index]
  rfl

#print axioms shared_footprint_resolved
#print axioms supplied_row_inside
#print axioms matrix_source_original_coverage
end AmpereTiledMatmul.NativeFrame
