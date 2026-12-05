import Kernels.AmpereTiledMatmul.WitnessReadGraphProof
import Kernels.AmpereTiledMatmul.ComponentTileByteProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Derive the physical identity and payload of one actual shared access.
The original layout and successful constructor are retained. -/
theorem shared_constructed_byte (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar) (alignment : Nat)
    (access : MemoryAccess SymbolicByte) (small : raw.toNat<2^32)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
      .sharedCTA raw payload alignment=.ok access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (actual : access.atPhysical (memory p).layout byte value) :
    ∃ i : Fin payload.size,
      byte=⟨4+((geometry p).threadId thread).cta.block,raw.toNat+i.val⟩ ∧ value=payload.bytes i := by
  obtain ⟨address,resolved,space,base,size,bytes,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread)
      .sharedCTA raw payload alignment access made
  have expected : (memory p).addressing.resolve ((geometry p).threadId thread) .sharedCTA raw=
      some ⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate raw⟩:=rfl
  have same:=Option.some.inj (resolved.symm.trans expected)
  subst address
  obtain ⟨i,mapped,valueEq⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp actual
  have allocation : byte.allocation=4+((geometry p).threadId thread).cta.block:=by
    simp only [memory,show (access.footprint.byteAt i).space=
      .shared ((geometry p).threadId thread).cta from space] at mapped
    split at mapped
    · cases mapped;rfl
    · cases mapped
  have offset:=shared_layout_physical_offset p ((geometry p).threadId thread).cta
    (access.footprint.byteAt i) byte space mapped
  rw [Footprint.at_toNat,base,truncate32_fixed raw small] at offset
  refine ⟨i.cast size,?_,valueEq.symm.trans
    (MemoryAccess.payload_apply_of_heq access payload.bytes size bytes i)⟩
  exact congrArg₂ PhysicalByte.mk allocation offset

theorem a_matrix_payload_input (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8) (byte : Fin 2) :
    (aMatrixPayload p c slice component).bytes byte=
      c.initial ⟨0,aCopyByteOffset p
        (warpPeer p c.thread (aComponentProducer ((geometry p).threadId c.thread).lane component))
        slice.val (aComponentCopyByte ((geometry p).threadId c.thread).lane component byte)⟩ := by
  have elementEq : (⟨2*(component.val/2)+component.val%2,by omega⟩ : Fin 8)=component:=by
    apply Fin.ext
    change 2*(component.val/2)+component.val%2=component.val
    omega
  have known:=a_component_initial_bytes_as_tile p c.initial c.a c.b c.pre c.thread c.active
    slice.val slice.isLt component byte
  simpa only [aMatrixPayload,aValues,elementEq] using known.symm

theorem a_matrix_access_bytes (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 8) :
    ∃ size : (aMatrixAccess p c slice component).footprint.size=2,
      ∀ i : Fin (aMatrixAccess p c slice component).footprint.size,
        (aMatrixAccess p c slice component).payload i=
          c.initial ⟨0,aCopyByteOffset p
            (warpPeer p c.thread (aComponentProducer ((geometry p).threadId c.thread).lane component))
            slice.val (aComponentCopyByte ((geometry p).threadId c.thread).lane component (i.cast size))⟩ := by
  obtain ⟨_,_,_,_,size,bytes,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId c.thread) .sharedCTA
      (aMatrixPointer p c.thread component) (aMatrixPayload p c slice component) 2
      (aMatrixAccess p c slice component) (a_matrix_access_valid p c slice component).1
  refine ⟨size,?_⟩
  intro i
  exact (MemoryAccess.payload_apply_of_heq (aMatrixAccess p c slice component)
    (aMatrixPayload p c slice component).bytes size bytes i).trans
      (a_matrix_payload_input p c slice component (i.cast size))

theorem b_matrix_payload_input (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4) (byte : Fin 2) :
    (bMatrixPayload p c slice component).bytes byte=
      c.initial ⟨1,bCopyByteOffset p
        (warpPeer p c.thread (bComponentProducer ((geometry p).threadId c.thread).lane component))
        slice.val (bComponentCopyByte ((geometry p).threadId c.thread).lane component byte)⟩ := by
  have elementEq : (⟨2*(component.val/2)+component.val%2,by omega⟩ : Fin 4)=component:=by
    apply Fin.ext
    change 2*(component.val/2)+component.val%2=component.val
    omega
  have known:=b_component_initial_bytes_as_tile p c.initial c.a c.b c.pre c.thread c.active
    slice.val slice.isLt component byte
  simpa only [bMatrixPayload,bValues,elementEq] using known.symm

theorem b_matrix_access_bytes (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (component : Fin 4) :
    ∃ size : (bMatrixAccess p c slice component).footprint.size=2,
      ∀ i : Fin (bMatrixAccess p c slice component).footprint.size,
        (bMatrixAccess p c slice component).payload i=
          c.initial ⟨1,bCopyByteOffset p
            (warpPeer p c.thread (bComponentProducer ((geometry p).threadId c.thread).lane component))
            slice.val (bComponentCopyByte ((geometry p).threadId c.thread).lane component (i.cast size))⟩ := by
  obtain ⟨_,_,_,_,size,bytes,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId c.thread) .sharedCTA
      (bMatrixPointer p c.thread component) (bMatrixPayload p c slice component) 2
      (bMatrixAccess p c slice component) (b_matrix_access_valid p c slice component).1
  refine ⟨size,?_⟩
  intro i
  exact (MemoryAccess.payload_apply_of_heq (bMatrixAccess p c slice component)
    (bMatrixPayload p c slice component).bytes size bytes i).trans
      (b_matrix_payload_input p c slice component (i.cast size))

#print axioms shared_constructed_byte
#print axioms a_matrix_access_bytes
#print axioms b_matrix_access_bytes
end AmpereTiledMatmul.Witness
