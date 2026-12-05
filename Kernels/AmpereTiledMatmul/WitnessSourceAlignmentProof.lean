import Kernels.AmpereTiledMatmul.WitnessSourceAccessProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem a_source_aligned (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) :
    (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val).toNat%16=0 := by
  have inside:=a_copy_byte_offset_bound p c.initial c.a c.b c.pre c.thread c.active
    slice.val slice.isLt ⟨0,by decide⟩
  have positive : 0<p.elements .a:=by
    change 0<p.m.toNat*p.k.toNat
    omega
  have aligned : p.a.toNat%16=0:=c.pre.aligned .a positive
  have offsetMultiple : 16∣2*(aCopyStartElement p c.thread+16*slice.val):=by
    obtain ⟨tiles,inner⟩:=c.pre.innerDivisible
    refine ⟨2*(16*(tileIndex p c.thread/(p.n.toNat/8))+
      ((geometry p).threadId c.thread).lane.val/2)*tiles+
      ((geometry p).threadId c.thread).lane.val%2+2*slice.val,?_⟩
    dsimp only [aCopyStartElement]
    generalize slice.val=step
    rw [inner]
    ring
  rw [(a_source_nat_bound p c slice).1]
  simp only [Nat.add_mod,aligned,Nat.mod_eq_zero_of_dvd offsetMultiple,Nat.zero_add,Nat.zero_mod]

theorem b_source_aligned (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) :
    (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val).toNat%8=0 := by
  have inside:=b_copy_byte_offset_bound p c.initial c.a c.b c.pre c.thread c.active
    slice.val slice.isLt ⟨0,by decide⟩
  have positive : 0<p.elements .b:=by
    change 0<p.k.toNat*p.n.toNat
    omega
  have aligned16 : p.b.toNat%16=0:=c.pre.aligned .b positive
  have aligned : p.b.toNat%8=0:=Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (by decide : 8∣16) (Nat.dvd_of_mod_eq_zero aligned16))
  have offsetMultiple : 8∣2*(bCopyStartElement p c.thread+16*slice.val):=by
    obtain ⟨tiles,inner⟩:=c.pre.innerDivisible
    refine ⟨4*(8*(tileIndex p c.thread%(p.n.toNat/8))+
      ((geometry p).threadId c.thread).lane.val/4)*tiles+
      ((geometry p).threadId c.thread).lane.val%4+4*slice.val,?_⟩
    dsimp only [bCopyStartElement]
    generalize slice.val=step
    rw [inner]
    ring
  rw [(b_source_nat_bound p c slice).1]
  simp only [Nat.add_mod,aligned,Nat.mod_eq_zero_of_dvd offsetMultiple,Nat.zero_add,Nat.zero_mod]

noncomputable def aPayload (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) : EncodedScalar:=
  ⟨16,by decide,fun i=>c.initial ⟨0,aCopyByteOffset p c.thread slice.val i⟩⟩
noncomputable def bPayload (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) : EncodedScalar:=
  ⟨8,by decide,fun i=>c.initial ⟨1,bCopyByteOffset p c.thread slice.val i⟩⟩

theorem a_read_access_exists (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
        .global (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
        (aPayload p c slice) 16=.ok access ∧
      access.footprint.space=.global p.launch.device ∧
      access.footprint.base=pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val ∧
      access.footprint.size=16 ∧ HEq access.payload (aPayload p c slice).bytes := by
  apply global_access_exists p c.thread _ (aPayload p c slice) (a_source_aligned p c slice)
  · change (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val).toNat+16≤2^64
    rw [(a_source_nat_bound p c slice).1]
    exact (a_source_nat_bound p c slice).2
  · intro i
    rw [a_copy_byte_layout p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt i]
    rfl

theorem b_read_access_exists (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
        .global (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
        (bPayload p c slice) 8=.ok access ∧
      access.footprint.space=.global p.launch.device ∧
      access.footprint.base=pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val ∧
      access.footprint.size=8 ∧ HEq access.payload (bPayload p c slice).bytes := by
  apply global_access_exists p c.thread _ (bPayload p c slice) (b_source_aligned p c slice)
  · change (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val).toNat+8≤2^64
    rw [(b_source_nat_bound p c slice).1]
    exact (b_source_nat_bound p c slice).2
  · intro i
    rw [b_copy_byte_layout p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt i]
    rfl

#print axioms a_source_aligned
#print axioms b_source_aligned
#print axioms a_read_access_exists
#print axioms b_read_access_exists
end AmpereTiledMatmul.Witness
