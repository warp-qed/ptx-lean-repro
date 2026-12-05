import Kernels.AmpereTiledMatmul.HistoryProof
namespace AmpereTiledMatmul
open PTX.Model

/-- Exact recurrence of the actual 32-bit +16 instruction, including wraps
outside the bounded application range. -/
theorem counter_at_zero_closed (count : Nat) :
    counterAt 0 count=BitVec.ofNat 32 (16*count) := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    change counterAt 0 count+16=BitVec.ofNat 32 (16*(count+1))
    rw [ih]
    change BitVec.ofNat 32 (16*count)+BitVec.ofNat 32 16=_
    rw [BitVec.ofNat_add_ofNat]
    congr 1

/-- Keep the pointer arithmetic modular; a one-past-final pointer may wrap
without being dereferenced. Active-access bounds are a separate obligation. -/
theorem pointer_at_closed (base : BitVec 64) (count : Nat) :
    pointerAt base count=base+BitVec.ofNat 64 (32*count) := by
  induction count with
  | zero=>simp [pointerAt]
  | succ count ih=>
    change pointerAt base count+32=base+BitVec.ofNat 64 (32*(count+1))
    rw [ih,BitVec.add_assoc]
    have increment : BitVec.ofNat 64 (32*count)+32=BitVec.ofNat 64 (32*(count+1)):=by
      change BitVec.ofNat 64 (32*count)+BitVec.ofNat 64 32=_
      rw [BitVec.ofNat_add_ofNat]
      congr 1
    rw [increment]

theorem counter_at_zero_nat_of_bound (k : Word) (count : Nat)
    (bound : count≤k.toNat/16) : (counterAt 0 count).toNat=16*count := by
  have wordBound:=k.isLt
  have small : 16*count<2^32:=by omega
  rw [counter_at_zero_closed]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem loop_inactive_nat (counter k : Word) :
    loopInactive counter k=true ↔ k.toNat≤counter.toNat := by
  simp [loopInactive,integerCompare,BitVec.ule]

theorem loop_active_before_tiles (k : Word) (count : Nat)
    (before : count<k.toNat/16) : loopInactive (counterAt 0 count) k=false := by
  cases inactive : loopInactive (counterAt 0 count) k with
  | false=>rfl
  | true=>
    have wrong:=(loop_inactive_nat (counterAt 0 count) k).mp inactive
    rw [counter_at_zero_nat_of_bound k count (Nat.le_of_lt before)] at wrong
    omega

/-- Uses the original Pre's divisibility fact, and includes K=0. -/
theorem loop_inactive_at_tile_count (k : Word) (divisible : 16∣k.toNat) :
    loopInactive (counterAt 0 (k.toNat/16)) k=true := by
  have remainder : k.toNat%16=0:=Nat.mod_eq_zero_of_dvd divisible
  have division:=Nat.mod_add_div k.toNat 16
  have exactCount : 16*(k.toNat/16)=k.toNat:=by omega
  apply (loop_inactive_nat (counterAt 0 (k.toNat/16)) k).mpr
  rw [counter_at_zero_nat_of_bound k (k.toNat/16) (by omega),exactCount]

#print axioms counter_at_zero_closed
#print axioms pointer_at_closed
#print axioms counter_at_zero_nat_of_bound
#print axioms loop_inactive_nat
#print axioms loop_active_before_tiles
#print axioms loop_inactive_at_tile_count
end AmpereTiledMatmul
