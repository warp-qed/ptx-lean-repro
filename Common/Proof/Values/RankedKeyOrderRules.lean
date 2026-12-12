import Common.Proof.Values.FiniteRules

namespace PTX.Model

/-- A bounded secondary index makes the encoded key order lexicographic.
This is finite numbering arithmetic, not an execution or memory ordering. -/
theorem ranked_key_lt_iff (stride firstRank secondRank first second : Nat)
    (firstBound : first<stride) (secondBound : second<stride) :
    firstRank*stride+first<secondRank*stride+second ↔
      firstRank<secondRank ∨ firstRank=secondRank ∧ first<second := by
  have separated (r s i j : Nat) (bound : i<stride) (less : r<s) :
      r*stride+i<s*stride+j := by
    have scaled:=Nat.mul_le_mul_right stride (Nat.succ_le_of_lt less)
    change (r+1)*stride≤s*stride at scaled
    rw [Nat.add_mul,Nat.one_mul] at scaled
    omega
  constructor
  · intro ordered
    rcases Nat.lt_trichotomy firstRank secondRank with before | same | after
    · exact Or.inl before
    · exact Or.inr ⟨same,by rw [same] at ordered;omega⟩
    · have reverse:=separated secondRank firstRank second first secondBound after
      omega
  · rintro (before | ⟨same,before⟩)
    · exact separated firstRank secondRank first second firstBound before
    · rw [same]
      omega

/-- Changing the finite key stride keeps order when both indices fit.
Useful when a graph grows a tail but retains its actual prefix event IDs. -/
theorem ranked_key_lt_stride_invariant (oldStride newStride firstRank secondRank first second : Nat)
    (firstOld : first<oldStride) (secondOld : second<oldStride)
    (firstNew : first<newStride) (secondNew : second<newStride) :
    firstRank*oldStride+first<secondRank*oldStride+second ↔
      firstRank*newStride+first<secondRank*newStride+second :=
  (ranked_key_lt_iff oldStride firstRank secondRank first second firstOld secondOld).trans
    (ranked_key_lt_iff newStride firstRank secondRank first second firstNew secondNew).symm

theorem ranked_key_le_stride_invariant (oldStride newStride firstRank secondRank first second : Nat)
    (firstOld : first<oldStride) (secondOld : second<oldStride)
    (firstNew : first<newStride) (secondNew : second<newStride) :
    firstRank*oldStride+first≤secondRank*oldStride+second ↔
      firstRank*newStride+first≤secondRank*newStride+second := by
  have reversed:=not_congr (ranked_key_lt_stride_invariant oldStride newStride secondRank firstRank
    second first secondOld firstOld secondNew firstNew)
  simpa only [Nat.not_lt] using reversed

#print axioms ranked_key_lt_stride_invariant
#print axioms ranked_key_le_stride_invariant
end PTX.Model
