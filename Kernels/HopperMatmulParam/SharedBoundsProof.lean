import Kernels.HopperMatmulParam.GeometryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Finite byte-level layout facts for the two actual 64x16 half buffers.
The proof is reduced by Lean's kernel, without native_decide/bv_decide. -/
theorem a_shared_bounds :
    ∀ (stage : Fin 2) (element : Fin 1024),
      let base:=2048*stage.val
      let address:=swizzle16 .b32
        (BitVec.ofNat 64 base+BitVec.ofNat 64 (2*element.val))
      base≤address.toNat ∧ address.toNat+2≤base+2048 ∧ address.toNat%2=0 := by
  decide

theorem b_shared_bounds :
    ∀ (stage : Fin 2) (element : Fin 128),
      let base:=4096+256*stage.val
      let address:=swizzle16 .b32
        (BitVec.ofNat 64 base+BitVec.ofNat 64 (2*element.val))
      base≤address.toNat ∧ address.toNat+2≤base+256 ∧ address.toNat%2=0 := by
  decide

theorem a_tma_shared_bounds (p : Params) (stage : Fin 2) (element : Fin 1024) :
    2048*stage.val≤((aMap p).sharedByte
      (descriptorDecodeBytes (aBufferStart stage)) element.val).toNat ∧
    ((aMap p).sharedByte (descriptorDecodeBytes (aBufferStart stage))
      element.val).toNat+2≤2048*stage.val+2048 ∧
    ((aMap p).sharedByte (descriptorDecodeBytes (aBufferStart stage))
      element.val).toNat%2=0 := by
  rw [a_buffer_start_bytes]
  simpa only [aMap,tileMap,TensorMap2D.sharedByte,TensorElementType.bytes,Nat.mul_comm]
    using a_shared_bounds stage element

theorem b_tma_shared_bounds (p : Params) (stage : Fin 2) (element : Fin 128) :
    4096+256*stage.val≤((bMap p).sharedByte
      (descriptorDecodeBytes (bBufferStart stage)) element.val).toNat ∧
    ((bMap p).sharedByte (descriptorDecodeBytes (bBufferStart stage))
      element.val).toNat+2≤4096+256*stage.val+256 ∧
    ((bMap p).sharedByte (descriptorDecodeBytes (bBufferStart stage))
      element.val).toNat%2=0 := by
  rw [b_buffer_start_bytes]
  simpa only [bMap,tileMap,TensorMap2D.sharedByte,TensorElementType.bytes,Nat.mul_comm]
    using b_shared_bounds stage element

theorem shared_byte_resolves (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (address : BitVec 64) (bound : address.toNat<4624) :
    (memory p initial).layout ⟨.shared ((geometry p).threadId thread).cta,address⟩=
      some ⟨6,address.toNat⟩ := by
  simp [memory,thread_cta,bound]

#print axioms a_shared_bounds
#print axioms b_shared_bounds
#print axioms a_tma_shared_bounds
#print axioms b_tma_shared_bounds
#print axioms shared_byte_resolves
end HopperMatmulParam
