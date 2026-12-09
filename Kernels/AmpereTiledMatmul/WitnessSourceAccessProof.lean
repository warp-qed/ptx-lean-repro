import Kernels.AmpereTiledMatmul.WitnessQueryProof
import Common.Proof.Execution.Memory.MemoryAccessRules

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Positive actual common-constructor access for this kernel's direct global
addressing. All allocation/nowrap/alignment obligations are explicit. -/
theorem global_access_exists (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar)
    (aligned : raw.toNat%payload.size=0) (bounded : raw.toNat+payload.size≤2^64)
    (allocated : ∀ i : Fin payload.size,
      ((memory p).layout ⟨.global p.launch.device,raw+BitVec.ofNat 64 i.val⟩).isSome) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
        .global raw payload payload.size=.ok access ∧
      access.footprint.space=.global p.launch.device ∧
      access.footprint.base=raw ∧ access.footprint.size=payload.size ∧
      HEq access.payload payload.bytes := by
  let access : MemoryAccess SymbolicByte:=
    ⟨⟨.global p.launch.device,raw,payload.size,payload.positive,bounded⟩,payload.bytes⟩
  refine ⟨access,?_,rfl,rfl,rfl,HEq.rfl⟩
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p)
    ((geometry p).threadId thread) .global raw payload payload.size
    ⟨.global p.launch.device,raw⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId]
  · exact payload.positive
  · exact aligned
  · exact aligned
  · intro i
    have addressEq : raw+BitVec.ofNat 64 i.val=BitVec.ofNat 64 (raw.toNat+i.val):=by
      rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,addressEq]
  · intro i
    have addressEq : raw+BitVec.ofNat 64 i.val=BitVec.ofNat 64 (raw.toNat+i.val):=by
      rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simpa only [Footprint.byteAt,addressEq] using allocated i

/-- Nonwrapping actual A source in every executed slice, independently of
consistency or any read-value theorem. -/
theorem a_source_nat_bound (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) :
    (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val).toNat=
      p.a.toNat+2*(aCopyStartElement p c.thread+16*slice.val) ∧
    p.a.toNat+2*(aCopyStartElement p c.thread+16*slice.val)+16≤2^64 := by
  have lastBound:=a_copy_byte_offset_bound p c.initial c.a c.b c.pre c.thread c.active
    slice.val slice.isLt ⟨15,by decide⟩
  have noWrap:=c.pre.noWrap .a
  change p.a.toNat+2*(p.m.toNat*p.k.toNat)≤2^64 at noWrap
  change 2*(aCopyStartElement p c.thread+16*slice.val)+15<2*(p.m.toNat*p.k.toNat) at lastBound
  have endBound : p.a.toNat+2*(aCopyStartElement p c.thread+16*slice.val)+16≤2^64:=by omega
  have valueSmall : p.a.toNat+2*(aCopyStartElement p c.thread+16*slice.val)<2^64:=by omega
  have offsetSmall : 2*(aCopyStartElement p c.thread+16*slice.val)<2^64:=by omega
  have closed:=a_copy_byte_pointer_closed p c.thread c.pre.fullWarps.2 slice.val ⟨0,by decide⟩
  simp only [aCopyByteOffset,Nat.add_zero,show BitVec.ofNat 64 (0:Nat)=0 from rfl,BitVec.add_zero] at closed
  have closedPointer : pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val=
      p.a+BitVec.ofNat 64 (2*(aCopyStartElement p c.thread+16*slice.val)):=by
    simpa using closed
  refine ⟨?_,endBound⟩
  rw [closedPointer,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt offsetSmall,Nat.mod_eq_of_lt valueSmall]

theorem b_source_nat_bound (p : Params) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) :
    (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val).toNat=
      p.b.toNat+2*(bCopyStartElement p c.thread+16*slice.val) ∧
    p.b.toNat+2*(bCopyStartElement p c.thread+16*slice.val)+8≤2^64 := by
  have lastBound:=b_copy_byte_offset_bound p c.initial c.a c.b c.pre c.thread c.active
    slice.val slice.isLt ⟨7,by decide⟩
  have noWrap:=c.pre.noWrap .b
  change p.b.toNat+2*(p.k.toNat*p.n.toNat)≤2^64 at noWrap
  change 2*(bCopyStartElement p c.thread+16*slice.val)+7<2*(p.k.toNat*p.n.toNat) at lastBound
  have endBound : p.b.toNat+2*(bCopyStartElement p c.thread+16*slice.val)+8≤2^64:=by omega
  have valueSmall : p.b.toNat+2*(bCopyStartElement p c.thread+16*slice.val)<2^64:=by omega
  have offsetSmall : 2*(bCopyStartElement p c.thread+16*slice.val)<2^64:=by omega
  have closed:=b_copy_byte_pointer_closed p c.thread c.pre.fullWarps.2 slice.val ⟨0,by decide⟩
  simp only [bCopyByteOffset,Nat.add_zero,show BitVec.ofNat 64 (0:Nat)=0 from rfl,BitVec.add_zero] at closed
  have closedPointer : pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val=
      p.b+BitVec.ofNat 64 (2*(bCopyStartElement p c.thread+16*slice.val)):=by
    simpa using closed
  refine ⟨?_,endBound⟩
  rw [closedPointer,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt offsetSmall,Nat.mod_eq_of_lt valueSmall]

#print axioms global_access_exists
#print axioms a_source_nat_bound
#print axioms b_source_nat_bound
end AmpereTiledMatmul.Witness
