import Kernels.AmpereTiledMatmul.InputTileProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem a_component_initial_bytes_as_tile (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (element : Fin 8) (byte : Fin 2) :
    initial ⟨0,aCopyByteOffset p
      (warpPeer p thread (aComponentProducer ((geometry p).threadId thread).lane element))
      slice (aComponentCopyByte ((geometry p).threadId thread).lane element byte)⟩=
    realBytes .f16
      (aInputTile p initial a b pre thread active slice before
        (mma16816A ((geometry p).threadId thread).lane element).row
        (mma16816A ((geometry p).threadId thread).lane element).column) byte := by
  rw [a_component_input_byte_offset]
  exact pre_input_a_element_byte p initial a b pre
    ⟨_,active_input_tile_row_bound p initial a b pre thread active
      (mma16816A ((geometry p).threadId thread).lane element).row⟩
    ⟨_,input_slice_coordinate_bound p initial a b pre slice before
      (mma16816A ((geometry p).threadId thread).lane element).column⟩ byte

theorem b_component_initial_bytes_as_tile (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (element : Fin 4) (byte : Fin 2) :
    initial ⟨1,bCopyByteOffset p
      (warpPeer p thread (bComponentProducer ((geometry p).threadId thread).lane element))
      slice (bComponentCopyByte ((geometry p).threadId thread).lane element byte)⟩=
    realBytes .f16
      (bInputTile p initial a b pre thread active slice before
        (mma16816B ((geometry p).threadId thread).lane element).row
        (mma16816B ((geometry p).threadId thread).lane element).column) byte := by
  rw [b_component_input_byte_offset]
  exact pre_input_b_element_byte p initial a b pre
    ⟨_,input_slice_coordinate_bound p initial a b pre slice before
      (mma16816B ((geometry p).threadId thread).lane element).row⟩
    ⟨_,active_input_tile_column_bound p initial a b pre thread active
      (mma16816B ((geometry p).threadId thread).lane element).column⟩ byte

#print axioms a_component_initial_bytes_as_tile
#print axioms b_component_initial_bytes_as_tile
end AmpereTiledMatmul.Verification
