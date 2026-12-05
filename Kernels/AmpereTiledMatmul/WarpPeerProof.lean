import Kernels.AmpereTiledMatmul.MatrixBComponentAddressProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Change only the lane within an existing source warp. The constructed
coordinate belongs to the original launch geometry, including its bounds. -/
def warpPeer (p : Params) (thread : ThreadCoord (geometry p)) (lane : Fin 32) :
    ThreadCoord (geometry p) :=
  ⟨thread.block,⟨⟨32*warpRank p thread+lane.val,by
    change 32*warpRank p thread+lane.val<32*p.warps
    have rankBound:=warp_rank_lt p thread
    have laneBound:=lane.isLt
    omega⟩,thread.localThread.y,thread.localThread.z⟩⟩

theorem warp_peer_rank (p : Params) (thread : ThreadCoord (geometry p)) (lane : Fin 32) :
    warpRank p (warpPeer p thread lane)=warpRank p thread := by
  change (32*warpRank p thread+lane.val)/32=warpRank p thread
  have laneBound:=lane.isLt
  omega

theorem warp_peer_cta (p : Params) (thread : ThreadCoord (geometry p)) (lane : Fin 32) :
    ((geometry p).threadId (warpPeer p thread lane)).cta=((geometry p).threadId thread).cta := rfl

theorem warp_peer_warp (p : Params) (thread : ThreadCoord (geometry p)) (lane : Fin 32) :
    ((geometry p).threadId (warpPeer p thread lane)).warp=((geometry p).threadId thread).warp := by
  rw [thread_id_warp,warp_peer_rank,thread_id_warp]

theorem warp_peer_lane (p : Params) (thread : ThreadCoord (geometry p)) (lane : Fin 32) :
    ((geometry p).threadId (warpPeer p thread lane)).lane=lane := by
  apply Fin.ext
  rw [thread_id_lane]
  change (32*warpRank p thread+lane.val)%32=lane.val
  have laneBound:=lane.isLt
  omega

theorem warp_peer_tile (p : Params) (thread : ThreadCoord (geometry p)) (lane : Fin 32) :
    tileIndex p (warpPeer p thread lane)=tileIndex p thread := by
  simp only [tileIndex,warpPeer,warp_peer_rank]
  congr 1
  exact warp_peer_rank p thread lane

theorem warp_peer_activity (p : Params) (thread : ThreadCoord (geometry p)) (lane : Fin 32)
    (hw : p.warps≤32) :
    tileInactive p (warpPeer p thread lane) p.m p.n=tileInactive p thread p.m p.n := by
  have word : tileWord p (warpPeer p thread lane)=tileWord p thread:=by
    apply BitVec.eq_of_toNat_eq
    rw [tile_word_value p (warpPeer p thread lane) hw,tile_word_value p thread hw,warp_peer_tile]
  simp only [tileInactive,word]

#print axioms warp_peer_activity
end AmpereTiledMatmul.Verification
