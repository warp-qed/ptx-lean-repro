import Kernels.AmpereTiledMatmul.WitnessSourceAlignmentProof
import Kernels.AmpereTiledMatmul.SharedCopyLayoutProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem truncate32_fixed (raw : BitVec 64) (small : raw.toNat<2^32) :
    AddressWidth.b32.truncate raw=raw := by
  unfold AddressWidth.truncate
  change BitVec.ofNat 64 (raw.toNat%2^32)=raw
  rw [Nat.mod_eq_of_lt small,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- Constructor existence for an allocated interval in the actual owning
CTA's original shared buffer. No consistency or completion hypothesis. -/
theorem shared_access_exists (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (raw : BitVec 64) (payload : EncodedScalar)
    (aligned : raw.toNat%payload.size=0)
    (inside : raw.toNat+payload.size≤768*p.warps) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
        .sharedCTA raw payload payload.size=.ok access ∧
      access.footprint.space=.shared ((geometry p).threadId thread).cta ∧
      access.footprint.base=raw ∧ access.footprint.size=payload.size ∧
      HEq access.payload payload.bytes := by
  have positive:=payload.positive
  have small : raw.toNat<2^32:=by omega
  have bounded : raw.toNat+payload.size≤2^64:=by omega
  let footprint : Footprint:=
    ⟨.shared ((geometry p).threadId thread).cta,raw,payload.size,positive,bounded⟩
  let access : MemoryAccess SymbolicByte:=⟨footprint,payload.bytes⟩
  have truncRaw:=truncate32_fixed raw small
  have cluster : ((geometry p).threadId thread).cta.cluster.cluster=((geometry p).threadId thread).cta.block:=
    (thread_id_cta_cluster p thread).trans (thread_id_cta_block p thread).symm
  have blockBound : ((geometry p).threadId thread).cta.block<p.grid.toNat:=by
    rw [thread_id_cta_block]
    exact thread.block.x.isLt
  have byteEq (i : Fin payload.size) :
      raw+BitVec.ofNat 64 i.val=BitVec.ofNat 64 (raw.toNat+i.val):=by
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have byteSmall (i : Fin payload.size) : (raw+BitVec.ofNat 64 i.val).toNat<2^32:=by
    rw [byteEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show raw.toNat+i.val<2^64 by have ib:=i.isLt;omega)]
    have ib:=i.isLt
    omega
  refine ⟨access,?_,rfl,rfl,rfl,HEq.rfl⟩
  refine MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p)
    ((geometry p).threadId thread) .sharedCTA raw payload payload.size
    ⟨.shared ((geometry p).threadId thread).cta,raw⟩ ?_
    positive aligned aligned bounded ?_ ?_
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncRaw]
  · intro i
    have truncByte:=truncate32_fixed (raw+BitVec.ofNat 64 i.val) (byteSmall i)
    rw [byteEq] at truncByte
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncByte,Footprint.byteAt,byteEq]
  · intro i
    have within : (footprint.byteAt i).offset.toNat<768*p.warps:=by
      rw [Footprint.at_toNat]
      change raw.toNat+i.val<768*p.warps
      have ib:=i.isLt
      omega
    change ((memory p).layout (footprint.byteAt i)).isSome=true
    simp only [memory,show (footprint.byteAt i).space=
      .shared ((geometry p).threadId thread).cta from rfl]
    rw [if_pos ⟨rfl,rfl,cluster,blockBound,within⟩]
    rfl

#print axioms truncate32_fixed
#print axioms shared_access_exists
end AmpereTiledMatmul.Witness
