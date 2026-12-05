import Kernels.AmpereTiledMatmul.WitnessClassifiedCopyPayloadProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem a_matrix_pointer_component (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (component : Fin 8) :
    (aMatrixPointer p thread component).toNat=
      warpRank p thread*768+2*aComponentLinear ((geometry p).threadId thread).lane component := by
  let lane:=((geometry p).threadId thread).lane
  have matchedAll : ∀ (lane : Fin 32) (component : Fin 8),
      aRowOffset (aSelection lane component).addressLane+
        (aSelection lane component).column.val=aComponentLinear lane component:=by decide
  have matched:=matchedAll lane component
  rw [a_matrix_pointer_nat p thread hw component]
  change warpRank p thread*768+2*aRowOffset (aSelection lane component).addressLane+
    2*(aSelection lane component).column.val=warpRank p thread*768+2*aComponentLinear lane component
  omega

/-- Recover the exact producer lane and copy-byte offset of every actual
ldmatrix byte. The equality includes the real payload, not only addresses. -/
theorem a_matrix_read_producer_byte (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8)
    (byte : PhysicalByte) (value : SymbolicByte)
    (actual : (aMatrixAccess p c slice component).atPhysical (memory p).layout byte value) :
    ∃ i : Fin 2,
      byte=⟨4+((geometry p).threadId c.thread).cta.block,
        (sharedACopy p (warpPeer p c.thread (aComponentProducer ((geometry p).threadId c.thread).lane component))).toNat+
          (aComponentCopyByte ((geometry p).threadId c.thread).lane component i).val⟩ ∧
      value=c.initial ⟨0,aCopyByteOffset p
        (warpPeer p c.thread (aComponentProducer ((geometry p).threadId c.thread).lane component))
        slice.val (aComponentCopyByte ((geometry p).threadId c.thread).lane component i)⟩ := by
  have small : (aMatrixPointer p c.thread component).toNat<2^32:=by
    have bound:=a_matrix_pointer_bounds p c.thread c.pre.fullWarps.2 component
    have hw:=c.pre.fullWarps.2
    omega
  obtain ⟨i,byteEq,valueEq⟩:=shared_constructed_byte p c.thread
    (aMatrixPointer p c.thread component) (aMatrixPayload p c slice component) 2
    (aMatrixAccess p c slice component) small (a_matrix_access_valid p c slice component).1 byte value actual
  refine ⟨i,?_,valueEq.trans (a_matrix_payload_input p c slice component i)⟩
  have cover:=a_component_copy_cover p c.thread c.pre.fullWarps.2 component i
  have offset : (aMatrixPointer p c.thread component).toNat+i.val=
      (sharedACopy p (warpPeer p c.thread (aComponentProducer ((geometry p).threadId c.thread).lane component))).toNat+
        (aComponentCopyByte ((geometry p).threadId c.thread).lane component i).val:=by
    rw [a_matrix_pointer_component p c.thread c.pre.fullWarps.2 component]
    exact cover.symm
  rw [byteEq]
  exact congrArg (PhysicalByte.mk (4+((geometry p).threadId c.thread).cta.block)) offset

theorem b_matrix_pointer_component (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (component : Fin 4) :
    (bMatrixPointer p thread component).toNat=
      warpRank p thread*768+512+2*bComponentLinear ((geometry p).threadId thread).lane component := by
  let lane:=((geometry p).threadId thread).lane
  have matchedAll : ∀ (lane : Fin 32) (component : Fin 4),
      bRowOffset (bSelection lane component).addressLane+
        (bSelection lane component).column.val=bComponentLinear lane component:=by decide
  have matched:=matchedAll lane component
  rw [b_matrix_pointer_nat p thread hw component]
  change warpRank p thread*768+512+2*bRowOffset (bSelection lane component).addressLane+
    2*(bSelection lane component).column.val=warpRank p thread*768+512+2*bComponentLinear lane component
  omega

/-- Recover the exact producer lane and copy-byte offset of every actual
ldmatrix byte. The equality includes the real payload, not only addresses. -/
theorem b_matrix_read_producer_byte (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4)
    (byte : PhysicalByte) (value : SymbolicByte)
    (actual : (bMatrixAccess p c slice component).atPhysical (memory p).layout byte value) :
    ∃ i : Fin 2,
      byte=⟨4+((geometry p).threadId c.thread).cta.block,
        (sharedBCopy p (warpPeer p c.thread (bComponentProducer ((geometry p).threadId c.thread).lane component))).toNat+
          (bComponentCopyByte ((geometry p).threadId c.thread).lane component i).val⟩ ∧
      value=c.initial ⟨1,bCopyByteOffset p
        (warpPeer p c.thread (bComponentProducer ((geometry p).threadId c.thread).lane component))
        slice.val (bComponentCopyByte ((geometry p).threadId c.thread).lane component i)⟩ := by
  have small : (bMatrixPointer p c.thread component).toNat<2^32:=by
    have bound:=b_matrix_pointer_bounds p c.thread c.pre.fullWarps.2 component
    have hw:=c.pre.fullWarps.2
    omega
  obtain ⟨i,byteEq,valueEq⟩:=shared_constructed_byte p c.thread
    (bMatrixPointer p c.thread component) (bMatrixPayload p c slice component) 2
    (bMatrixAccess p c slice component) small (b_matrix_access_valid p c slice component).1 byte value actual
  refine ⟨i,?_,valueEq.trans (b_matrix_payload_input p c slice component i)⟩
  have cover:=b_component_copy_cover p c.thread c.pre.fullWarps.2 component i
  have offset : (bMatrixPointer p c.thread component).toNat+i.val=
      (sharedBCopy p (warpPeer p c.thread (bComponentProducer ((geometry p).threadId c.thread).lane component))).toNat+
        (bComponentCopyByte ((geometry p).threadId c.thread).lane component i).val:=by
    rw [b_matrix_pointer_component p c.thread c.pre.fullWarps.2 component]
    exact cover.symm
  rw [byteEq]
  exact congrArg (PhysicalByte.mk (4+((geometry p).threadId c.thread).cta.block)) offset

#print axioms a_matrix_read_producer_byte
#print axioms b_matrix_read_producer_byte
end AmpereTiledMatmul.Witness
