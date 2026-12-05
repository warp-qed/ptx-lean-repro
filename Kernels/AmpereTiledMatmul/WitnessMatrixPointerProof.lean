import Kernels.AmpereTiledMatmul.WitnessPublicationProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def aSelection (lane : Fin 32) (component : Fin 8) : LdMatrixSelection:=
  ldMatrixSelection .four false lane ⟨component.val/2,by change component.val/2<4;omega⟩
    ⟨component.val%2,by omega⟩
def bSelection (lane : Fin 32) (component : Fin 4) : LdMatrixSelection:=
  ldMatrixSelection .two false lane ⟨component.val/2,by change component.val/2<2;omega⟩
    ⟨component.val%2,by omega⟩

theorem a_selection_bounds : ∀ (lane : Fin 32) (component : Fin 8),
    let selection:=aSelection lane component
    2*aRowOffset selection.addressLane+2*selection.column.val+2≤512 := by decide
theorem b_selection_bounds : ∀ (lane : Fin 32) (component : Fin 4),
    let selection:=bSelection lane component
    selection.addressLane.val<16 ∧
      2*bRowOffset selection.addressLane+2*selection.column.val+2≤256 := by decide

def aMatrixPointer (p : Params) (thread : ThreadCoord (geometry p)) (component : Fin 8) : BitVec 64:=
  let selection:=aSelection ((geometry p).threadId thread).lane component
  (sharedARow p (warpPeer p thread selection.addressLane)).setWidth 64+
    BitVec.ofNat 64 (2*selection.column.val)
def bMatrixPointer (p : Params) (thread : ThreadCoord (geometry p)) (component : Fin 4) : BitVec 64:=
  let selection:=bSelection ((geometry p).threadId thread).lane component
  (sharedBRow p (warpPeer p thread selection.addressLane)).setWidth 64+
    BitVec.ofNat 64 (2*selection.column.val)

theorem a_matrix_pointer_nat (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (component : Fin 8) :
    let selection:=aSelection ((geometry p).threadId thread).lane component
    (aMatrixPointer p thread component).toNat=
      warpRank p thread*768+2*aRowOffset selection.addressLane+2*selection.column.val := by
  dsimp only
  let selection:=aSelection ((geometry p).threadId thread).lane component
  have row : ((sharedARow p (warpPeer p thread selection.addressLane)).setWidth 64).toNat=
      warpRank p thread*768+2*aRowOffset selection.addressLane:=by
    rw [BitVec.toNat_setWidth_of_le (by decide),shared_a_row_value p _ hw,warp_peer_rank,warp_peer_lane]
  have selectedBound:=a_selection_bounds ((geometry p).threadId thread).lane component
  change 2*aRowOffset selection.addressLane+2*selection.column.val+2≤512 at selectedBound
  have rankBound:=warp_rank_lt p thread
  change (((sharedARow p (warpPeer p thread selection.addressLane)).setWidth 64)+
    BitVec.ofNat 64 (2*selection.column.val)).toNat=_
  rw [BitVec.toNat_add,row,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2*selection.column.val<2^64 by omega),
    Nat.mod_eq_of_lt (show warpRank p thread*768+2*aRowOffset selection.addressLane+
      2*selection.column.val<2^64 by omega)]

theorem b_matrix_pointer_nat (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (component : Fin 4) :
    let selection:=bSelection ((geometry p).threadId thread).lane component
    (bMatrixPointer p thread component).toNat=
      warpRank p thread*768+512+2*bRowOffset selection.addressLane+2*selection.column.val := by
  dsimp only
  let selection:=bSelection ((geometry p).threadId thread).lane component
  have selectedBound:=b_selection_bounds ((geometry p).threadId thread).lane component
  change selection.addressLane.val<16 ∧
    2*bRowOffset selection.addressLane+2*selection.column.val+2≤256 at selectedBound
  have supplied : ((geometry p).threadId (warpPeer p thread selection.addressLane)).lane.val<16:=by
    rw [warp_peer_lane]
    exact selectedBound.1
  have row : ((sharedBRow p (warpPeer p thread selection.addressLane)).setWidth 64).toNat=
      warpRank p thread*768+512+2*bRowOffset selection.addressLane:=by
    rw [BitVec.toNat_setWidth_of_le (by decide),shared_b_supplied_row_value p _ hw supplied,
      warp_peer_rank,warp_peer_lane]
  have rankBound:=warp_rank_lt p thread
  change (((sharedBRow p (warpPeer p thread selection.addressLane)).setWidth 64)+
    BitVec.ofNat 64 (2*selection.column.val)).toNat=_
  rw [BitVec.toNat_add,row,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2*selection.column.val<2^64 by omega),
    Nat.mod_eq_of_lt (show warpRank p thread*768+512+2*bRowOffset selection.addressLane+
      2*selection.column.val<2^64 by omega)]

theorem a_matrix_pointer_bounds (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (component : Fin 8) :
    (aMatrixPointer p thread component).toNat%2=0 ∧
    (aMatrixPointer p thread component).toNat+2≤768*p.warps := by
  rw [a_matrix_pointer_nat p thread hw component]
  have selectedBound:=a_selection_bounds ((geometry p).threadId thread).lane component
  have rankBound:=warp_rank_lt p thread
  constructor <;> omega

theorem b_matrix_pointer_bounds (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (component : Fin 4) :
    (bMatrixPointer p thread component).toNat%2=0 ∧
    (bMatrixPointer p thread component).toNat+2≤768*p.warps := by
  rw [b_matrix_pointer_nat p thread hw component]
  have selectedBound:=(b_selection_bounds ((geometry p).threadId thread).lane component).2
  have rankBound:=warp_rank_lt p thread
  constructor <;> omega

#print axioms a_matrix_pointer_bounds
#print axioms b_matrix_pointer_bounds
end AmpereTiledMatmul.Witness
