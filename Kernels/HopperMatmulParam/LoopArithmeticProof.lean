import Kernels.HopperMatmulParam.RawExecutionProof
namespace HopperMatmulParam
open PTX.Model

/-- Actual unsigned comparisons are interpreted as comparisons of the
loaded words, without identifying those words with Pre's parameters. -/
theorem loop_flag_nat (counter tripCount : BitVec 32) :
    loopFlag counter tripCount=true ↔ (nextCounter counter).toNat<tripCount.toNat := by
  simp [loopFlag,integerCompare,BitVec.ult]

theorem refill_flag_nat (counter tripCount : BitVec 32) :
    refillFlag counter tripCount=true ↔ (refillCounter counter).toNat<tripCount.toNat := by
  simp [refillFlag,integerCompare,BitVec.ult]

theorem next_counter_nat (counter tripCount : BitVec 32) (before : counter.toNat<tripCount.toNat) :
    (nextCounter counter).toNat=counter.toNat+1 := by
  have bound:=tripCount.isLt
  change (counter.toNat+1)%4294967296=counter.toNat+1
  apply Nat.mod_eq_of_lt
  omega

theorem loop_continues_nat (counter tripCount : BitVec 32) (before : counter.toNat<tripCount.toNat) :
    loopFlag counter tripCount=true ↔ counter.toNat+1<tripCount.toNat := by
  rw [loop_flag_nat,next_counter_nat counter tripCount before]

theorem loop_finishes_nat (counter tripCount : BitVec 32) (before : counter.toNat<tripCount.toNat)
    (exit : loopFlag counter tripCount=false) :
    counter.toNat+1=tripCount.toNat := by
  have upper : counter.toNat+1≤tripCount.toNat := by omega
  have notBefore : ¬counter.toNat+1<tripCount.toNat := by
    intro h
    have yes:loopFlag counter tripCount=true:=(loop_continues_nat counter tripCount before).mpr h
    rw [exit] at yes
    cases yes
  omega

theorem pre_slice_bound (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    p.slices.toNat≤2^27 := by
  have bound:=pre.coordinateRange
  change 16*p.slices.toNat≤2147483648 at bound
  omega

/-- Once a loaded trip-count has separately been bound to Pre, the original
coordinate bound proves that the source's t+2 has no unsigned wrap. -/
theorem refill_counter_nat (counter tripCount : BitVec 32)
    (range : tripCount.toNat≤2^27) (before : counter.toNat<tripCount.toNat) :
    (refillCounter counter).toNat=counter.toNat+2 := by
  change (counter.toNat+2)%4294967296=counter.toNat+2
  apply Nat.mod_eq_of_lt
  omega

theorem refill_continues_nat (counter tripCount : BitVec 32)
    (range : tripCount.toNat≤2^27) (before : counter.toNat<tripCount.toNat) :
    refillFlag counter tripCount=true ↔ counter.toNat+2<tripCount.toNat := by
  rw [refill_flag_nat,refill_counter_nat counter tripCount range before]

#print axioms loop_flag_nat
#print axioms refill_flag_nat
#print axioms next_counter_nat
#print axioms loop_continues_nat
#print axioms loop_finishes_nat
#print axioms pre_slice_bound
#print axioms refill_counter_nat
#print axioms refill_continues_nat
end HopperMatmulParam
