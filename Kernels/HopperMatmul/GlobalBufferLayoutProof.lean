import Kernels.HopperMatmul.GlobalWriteSourceProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem pre_buffer_byte_pointer_nat (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (buffer : Buffer) (offset : Nat) (inside : offset<p.byteLength buffer) :
    (p.pointer buffer+BitVec.ofNat 64 offset).toNat=(p.pointer buffer).toNat+offset := by
  have noWrap:=pre.noWrap buffer
  have small : offset<2^64:=by omega
  have total : (p.pointer buffer).toNat+offset<2^64:=by omega
  simp only [BitVec.add_def,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total]

/-- Each original disjoint buffer resolves to its specified physical
allocation at every byte, without changing the priority-based layout. -/
theorem pre_buffer_byte_layout (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (buffer : Buffer) (offset : Nat) (inside : offset<p.byteLength buffer) :
    (memory p).layout ⟨.global p.launch.device,p.pointer buffer+BitVec.ofNat 64 offset⟩=
      some ⟨buffer.allocation,offset⟩ := by
  let position:=(p.pointer buffer).toNat+offset
  have lower : (p.pointer buffer).toNat≤position:=by dsimp [position];omega
  have upper : position<(p.pointer buffer).toNat+p.byteLength buffer:=by dsimp [position];omega
  have outside (other : Buffer) (different : other≠buffer) :
      ¬((p.pointer other).toNat≤position ∧ position<(p.pointer other).toNat+p.byteLength other) := by
    intro hit
    rcases pre.disjoint other buffer different with before | after
    · omega
    · omega
  have hit (other : Buffer) :
      ((p.pointer other).toNat≤position ∧ position<(p.pointer other).toNat+p.byteLength other) ↔ buffer=other := by
    constructor
    · intro member
      by_contra different
      exact outside other (Ne.symm different) member
    · intro equal
      subst other
      exact ⟨lower,upper⟩
  have hitA : (p.a.toNat≤position ∧ position<p.a.toNat+p.byteLength .a) ↔ buffer=.a:=hit .a
  have hitB : (p.b.toNat≤position ∧ position<p.b.toNat+p.byteLength .b) ↔ buffer=.b:=hit .b
  have hitC : (p.c.toNat≤position ∧ position<p.c.toNat+p.byteLength .c) ↔ buffer=.c:=hit .c
  have hitMapA : (p.mapA.toNat≤position ∧ position<p.mapA.toNat+128) ↔ buffer=.mapA:=hit .mapA
  have hitMapB : (p.mapB.toNat≤position ∧ position<p.mapB.toNat+128) ↔ buffer=.mapB:=hit .mapB
  have address:=pre_buffer_byte_pointer_nat p initial a b pre buffer offset inside
  simp only [memory,address,eq_self_iff_true,ite_true]
  change (if p.a.toNat≤position ∧ position<p.a.toNat+p.byteLength .a then
      some (⟨0,position-p.a.toNat⟩ : PhysicalByte) else
    if p.b.toNat≤position ∧ position<p.b.toNat+p.byteLength .b then
      some (⟨1,position-p.b.toNat⟩ : PhysicalByte) else
    if p.c.toNat≤position ∧ position<p.c.toNat+p.byteLength .c then
      some (⟨2,position-p.c.toNat⟩ : PhysicalByte) else
    if p.mapA.toNat≤position ∧ position<p.mapA.toNat+128 then
      some (⟨4,position-p.mapA.toNat⟩ : PhysicalByte) else
    if p.mapB.toNat≤position ∧ position<p.mapB.toNat+128 then
      some (⟨5,position-p.mapB.toNat⟩ : PhysicalByte) else none)=some (⟨buffer.allocation,offset⟩ : PhysicalByte)
  simp only [hitA,hitB,hitC,hitMapA,hitMapB]
  cases buffer <;> simp [position,Params.pointer,Buffer.allocation]

#print axioms pre_buffer_byte_pointer_nat
#print axioms pre_buffer_byte_layout
end HopperMatmul
