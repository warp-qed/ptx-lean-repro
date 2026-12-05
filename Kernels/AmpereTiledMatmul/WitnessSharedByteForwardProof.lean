import Kernels.AmpereTiledMatmul.WitnessCopyDataForwardProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The forward byte fact for a successfully constructed actual shared
access, using the original allocated CTA interval. -/
theorem shared_constructed_byte_at (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar) (alignment : Nat)
    (access : MemoryAccess SymbolicByte) (small : raw.toNat<2^32)
    (inside : raw.toNat+payload.size≤768*p.warps)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
      .sharedCTA raw payload alignment=.ok access) (i : Fin payload.size) :
    access.atPhysical (memory p).layout
      ⟨4+((geometry p).threadId thread).cta.block,raw.toNat+i.val⟩ (payload.bytes i) := by
  obtain ⟨address,resolved,space,base,size,bytes,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread)
      .sharedCTA raw payload alignment access made
  have expected : (memory p).addressing.resolve ((geometry p).threadId thread) .sharedCTA raw=
      some ⟨.shared ((geometry p).threadId thread).cta,AddressWidth.b32.truncate raw⟩:=rfl
  have same:=Option.some.inj (resolved.symm.trans expected)
  subst address
  let j : Fin access.footprint.size:=i.cast size.symm
  have location : (access.footprint.byteAt j).offset.toNat=raw.toNat+i.val:=by
    rw [Footprint.at_toNat,base,truncate32_fixed raw small]
    rfl
  have cluster : ((geometry p).threadId thread).cta.cluster.cluster=((geometry p).threadId thread).cta.block:=
    (thread_id_cta_cluster p thread).trans (thread_id_cta_block p thread).symm
  have blockBound : ((geometry p).threadId thread).cta.block<p.grid.toNat:=by
    rw [thread_id_cta_block]
    exact thread.block.x.isLt
  have within : (access.footprint.byteAt j).offset.toNat<768*p.warps:=by
    rw [location]
    have bound:=i.isLt
    omega
  refine (MemoryAccess.atPhysical_iff_index _ _ _ _).mpr ⟨j,?_,?_⟩
  · simp only [memory,show (access.footprint.byteAt j).space=
      .shared ((geometry p).threadId thread).cta from space]
    rw [if_pos ⟨rfl,rfl,cluster,blockBound,within⟩,location]
  · exact MemoryAccess.payload_apply_of_heq access payload.bytes size bytes j

#print axioms shared_constructed_byte_at
end AmpereTiledMatmul.Witness
