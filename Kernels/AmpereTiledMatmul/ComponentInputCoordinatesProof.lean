import Kernels.AmpereTiledMatmul.ActualSliceInputBytesProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem a_component_producer_coordinates :
    ∀ (lane : Fin 32) (element : Fin 8),
      (aComponentProducer lane element).val/2=(mma16816A lane element).row.val ∧
      8*((aComponentProducer lane element).val%2)+aComponentLinear lane element%8=
        (mma16816A lane element).column.val := by decide

theorem b_component_producer_coordinates :
    ∀ (lane : Fin 32) (element : Fin 4),
      (bComponentProducer lane element).val/4=(mma16816B lane element).column.val ∧
      4*((bComponentProducer lane element).val%4)+bComponentLinear lane element%4=
        (mma16816B lane element).row.val := by decide

/-- The exact source input byte index represented by an A matrix fragment.
Tile coordinates are those of the original launch and source tile dispatch. -/
theorem a_component_input_byte_offset (p : Params) (thread : ThreadCoord (geometry p))
    (slice : Nat) (element : Fin 8) (byte : Fin 2) :
    aCopyByteOffset p
      (warpPeer p thread (aComponentProducer ((geometry p).threadId thread).lane element))
      slice (aComponentCopyByte ((geometry p).threadId thread).lane element byte)=
      2*((16*(tileIndex p thread/(p.n.toNat/8))+(mma16816A ((geometry p).threadId thread).lane element).row.val)*p.k.toNat+
        (16*slice+(mma16816A ((geometry p).threadId thread).lane element).column.val))+byte.val := by
  let lane:=((geometry p).threadId thread).lane
  have coordinates:=a_component_producer_coordinates lane element
  dsimp only [lane] at coordinates
  simp only [aCopyByteOffset,aCopyStartElement,warp_peer_tile,warp_peer_lane,aComponentCopyByte]
  rw [coordinates.1]
  omega

theorem b_component_input_byte_offset (p : Params) (thread : ThreadCoord (geometry p))
    (slice : Nat) (element : Fin 4) (byte : Fin 2) :
    bCopyByteOffset p
      (warpPeer p thread (bComponentProducer ((geometry p).threadId thread).lane element))
      slice (bComponentCopyByte ((geometry p).threadId thread).lane element byte)=
      2*((8*(tileIndex p thread%(p.n.toNat/8))+(mma16816B ((geometry p).threadId thread).lane element).column.val)*p.k.toNat+
        (16*slice+(mma16816B ((geometry p).threadId thread).lane element).row.val))+byte.val := by
  let lane:=((geometry p).threadId thread).lane
  have coordinates:=b_component_producer_coordinates lane element
  dsimp only [lane] at coordinates
  simp only [bCopyByteOffset,bCopyStartElement,warp_peer_tile,warp_peer_lane,bComponentCopyByte]
  rw [coordinates.1]
  omega

#print axioms a_component_input_byte_offset
#print axioms b_component_input_byte_offset
end AmpereTiledMatmul.Verification
