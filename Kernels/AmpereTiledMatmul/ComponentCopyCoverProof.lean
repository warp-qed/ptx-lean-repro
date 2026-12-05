import Kernels.AmpereTiledMatmul.WarpPeerProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def aComponentLinear (lane : Fin 32) (element : Fin 8) : Nat :=
  16*(mma16816A lane element).row.val+(mma16816A lane element).column.val

def bComponentLinear (lane : Fin 32) (element : Fin 4) : Nat :=
  16*(mma16816B lane element).column.val+(mma16816B lane element).row.val

theorem a_component_linear_bound (lane : Fin 32) (element : Fin 8) :
    aComponentLinear lane element<256 := by
  have rowBound:=(mma16816A lane element).row.isLt
  have columnBound:=(mma16816A lane element).column.isLt
  unfold aComponentLinear
  omega

theorem b_component_linear_bound (lane : Fin 32) (element : Fin 4) :
    bComponentLinear lane element<128 := by
  have rowBound:=(mma16816B lane element).row.isLt
  have columnBound:=(mma16816B lane element).column.isLt
  unfold bComponentLinear
  omega

def aComponentProducer (lane : Fin 32) (element : Fin 8) : Fin 32 :=
  ⟨aComponentLinear lane element/8,by have bound:=a_component_linear_bound lane element;omega⟩

def bComponentProducer (lane : Fin 32) (element : Fin 4) : Fin 32 :=
  ⟨bComponentLinear lane element/4,by have bound:=b_component_linear_bound lane element;omega⟩

def aComponentCopyByte (lane : Fin 32) (element : Fin 8) (byte : Fin 2) : Fin 16 :=
  ⟨2*(aComponentLinear lane element%8)+byte.val,by
    have remainder:=Nat.mod_lt (aComponentLinear lane element) (by decide : 0<8)
    have byteBound:=byte.isLt
    omega⟩

def bComponentCopyByte (lane : Fin 32) (element : Fin 4) (byte : Fin 2) : Fin 8 :=
  ⟨2*(bComponentLinear lane element%4)+byte.val,by
    have remainder:=Nat.mod_lt (bComponentLinear lane element) (by decide : 0<4)
    have byteBound:=byte.isLt
    omega⟩

/-- Every two-byte A component lies inside the actual16-byte copy assigned to
one real peer lane. The proof is for source byte pointers, not element units. -/
theorem a_component_copy_cover (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (element : Fin 8) (byte : Fin 2) :
    let lane:=((geometry p).threadId thread).lane
    let producer:=warpPeer p thread (aComponentProducer lane element)
    (sharedACopy p producer).toNat+(aComponentCopyByte lane element byte).val=
      warpRank p thread*768+2*aComponentLinear lane element+byte.val := by
  dsimp only
  rw [shared_a_copy_value p _ hw,warp_peer_rank,warp_peer_lane]
  change warpRank p thread*768+16*(aComponentLinear ((geometry p).threadId thread).lane element/8)+
    (2*(aComponentLinear ((geometry p).threadId thread).lane element%8)+byte.val)=_
  omega

theorem b_component_copy_cover (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (element : Fin 4) (byte : Fin 2) :
    let lane:=((geometry p).threadId thread).lane
    let producer:=warpPeer p thread (bComponentProducer lane element)
    (sharedBCopy p producer).toNat+(bComponentCopyByte lane element byte).val=
      warpRank p thread*768+512+2*bComponentLinear lane element+byte.val := by
  dsimp only
  rw [shared_b_copy_value p _ hw,warp_peer_rank,warp_peer_lane]
  change warpRank p thread*768+512+8*(bComponentLinear ((geometry p).threadId thread).lane element/4)+
    (2*(bComponentLinear ((geometry p).threadId thread).lane element%4)+byte.val)=_
  omega

#print axioms a_component_copy_cover
#print axioms b_component_copy_cover
end AmpereTiledMatmul.Verification
