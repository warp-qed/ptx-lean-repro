import Kernels.HopperMatmulParam.WitnessOrdinaryBufferProof
import Kernels.HopperMatmulParam.SharedBoundsProof
import Common.Proof.Execution.Memory.MemoryAccessRules
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
/- Positive constructors for this kernel's actual global/shared environment.
These are derived access checks, not new instructions or memory axioms. -/
theorem global_access_exists (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar)
    (inputSpan : (memory p initial).addressing.parameterSpanCompatible ((geometry p).threadId thread) .global raw payload.size=true)
    (aligned : raw.toNat%payload.size=0) (bounded : raw.toNat+payload.size≤2^64)
    (allocated : ∀ i : Fin payload.size,
      ((memory p initial).layout ⟨.global p.launch.device,raw+BitVec.ofNat 64 i.val⟩).isSome) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
        .global raw payload payload.size=.ok access ∧
      access.footprint.space=.global p.launch.device ∧
      access.footprint.base=raw ∧ access.footprint.size=payload.size ∧
      HEq access.payload payload.bytes := by
  let access : MemoryAccess SymbolicByte:=
    ⟨⟨.global p.launch.device,raw,payload.size,payload.positive,bounded⟩,payload.bytes⟩
  refine ⟨access,?_,rfl,rfl,rfl,HEq.rfl⟩
  apply MachineState.makeMemoryAccess_of_valid (hinput := inputSpan) (memory p initial)
    ((geometry p).threadId thread) .global raw payload payload.size
    ⟨.global p.launch.device,raw⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,AddressModel.truncate64_eq,geometry,LaunchGeometry.threadId]
  · exact payload.positive
  · exact aligned
  · exact aligned
  · intro i
    have addressEq : raw+BitVec.ofNat 64 i.val=BitVec.ofNat 64 (raw.toNat+i.val):=by
      rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,AddressModel.truncate64_eq,geometry,LaunchGeometry.threadId,Footprint.byteAt,addressEq]
  · intro i
    have addressEq : raw+BitVec.ofNat 64 i.val=BitVec.ofNat 64 (raw.toNat+i.val):=by
      rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simpa only [Footprint.byteAt,addressEq] using allocated i

theorem truncate32_fixed (raw : BitVec 64) (small : raw.toNat<2^32) :
    AddressWidth.b32.truncate raw=raw := by
  unfold AddressWidth.truncate
  change BitVec.ofNat 64 (raw.toNat%2^32)=raw
  rw [Nat.mod_eq_of_lt small,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem shared_access_exists (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar)
    (aligned : raw.toNat%payload.size=0)
    (inside : raw.toNat+payload.size≤4624) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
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
  have byteEq (i : Fin payload.size) :
      raw+BitVec.ofNat 64 i.val=BitVec.ofNat 64 (raw.toNat+i.val):=by
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have byteSmall (i : Fin payload.size) : (raw+BitVec.ofNat 64 i.val).toNat<2^32:=by
    rw [byteEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show raw.toNat+i.val<2^64 by have ib:=i.isLt;omega)]
    have ib:=i.isLt
    omega
  refine ⟨access,?_,rfl,rfl,rfl,HEq.rfl⟩
  refine MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p initial)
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
    have within : (footprint.byteAt i).offset.toNat<4624:=by
      rw [Footprint.at_toNat]
      change raw.toNat+i.val<4624
      have ib:=i.isLt
      omega
    change ((memory p initial).layout (footprint.byteAt i)).isSome=true
    simp only [memory,show (footprint.byteAt i).space=
      .shared ((geometry p).threadId thread).cta from rfl]
    simp [thread_cta,within]


#print axioms global_access_exists
#print axioms truncate32_fixed
#print axioms shared_access_exists
end HopperMatmulParam.Witness
