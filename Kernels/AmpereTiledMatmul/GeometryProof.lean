import Kernels.AmpereTiledMatmul.HistoryProof
namespace AmpereTiledMatmul
open PTX.Model

theorem unit_coordinates (p : Params) (thread : ThreadCoord (geometry p)) :
    thread.localThread.y.val=0 ∧ thread.localThread.z.val=0 ∧
    thread.block.y.val=0 ∧ thread.block.z.val=0 := by
  have localY : thread.localThread.y.val<1:=thread.localThread.y.isLt
  have localZ : thread.localThread.z.val<1:=thread.localThread.z.isLt
  have blockY : thread.block.y.val<1:=thread.block.y.isLt
  have blockZ : thread.block.z.val<1:=thread.block.z.isLt
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem thread_id_warp (p : Params) (thread : ThreadCoord (geometry p)) :
    ((geometry p).threadId thread).warp=warpRank p thread := by
  obtain ⟨localY,localZ,_,_⟩:=unit_coordinates p thread
  simp [LaunchGeometry.threadId,Coord3.linear,geometry,localY,localZ,warpRank]

theorem thread_id_lane (p : Params) (thread : ThreadCoord (geometry p)) :
    ((geometry p).threadId thread).lane.val=thread.localThread.x.val%32 := by
  obtain ⟨localY,localZ,_,_⟩:=unit_coordinates p thread
  simp [LaunchGeometry.threadId,Coord3.linear,geometry,localY,localZ]

theorem thread_id_cta_block (p : Params) (thread : ThreadCoord (geometry p)) :
    ((geometry p).threadId thread).cta.block=thread.block.x.val := by
  obtain ⟨_,_,blockY,blockZ⟩:=unit_coordinates p thread
  simp [LaunchGeometry.threadId,Coord3.linear,geometry,blockY,blockZ]

theorem thread_id_cta_cluster (p : Params) (thread : ThreadCoord (geometry p)) :
    ((geometry p).threadId thread).cta.cluster.cluster=thread.block.x.val := by
  obtain ⟨_,_,blockY,blockZ⟩:=unit_coordinates p thread
  simp [LaunchGeometry.threadId,LaunchGeometry.clusterRank,geometry,blockY,blockZ]

theorem warp_rank_lt (p : Params) (thread : ThreadCoord (geometry p)) : warpRank p thread<p.warps := by
  have bound : thread.localThread.x.val<32*p.warps:=thread.localThread.x.isLt
  unfold warpRank
  omega

theorem thread_lane_word (p : Params) (thread : ThreadCoord (geometry p)) (hw : p.warps≤32) :
    laneWord p thread=BitVec.ofNat 32 ((geometry p).threadId thread).lane.val := by
  apply BitVec.eq_of_toNat_eq
  have small : ((geometry p).threadId thread).lane.val<2^32 :=
    Nat.lt_trans ((geometry p).threadId thread).lane.isLt (by decide)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,thread_id_lane]
  exact lane_word_value p thread hw

#print axioms thread_id_warp
#print axioms thread_id_lane
#print axioms thread_id_cta_cluster
#print axioms thread_lane_word
end AmpereTiledMatmul
