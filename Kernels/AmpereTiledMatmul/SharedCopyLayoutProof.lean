import Kernels.AmpereTiledMatmul.SharedWriteOrderingProof
import Kernels.AmpereTiledMatmul.SharedLayoutProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem shared_pointer_truncate_toNat (value : BitVec 32) :
    (AddressWidth.b32.truncate (value.setWidth 64)).toNat=value.toNat := by
  unfold AddressWidth.truncate
  rw [BitVec.toNat_ofNat,BitVec.toNat_setWidth_of_le (by decide)]
  change (value.toNat%2^32)%2^64=value.toNat
  rw [Nat.mod_eq_of_lt value.isLt,Nat.mod_eq_of_lt (Nat.lt_trans value.isLt (by decide))]

theorem classified_copy_base_toNat (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (isB : Bool) (instruction : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (classified : SharedCopyWriteAt p thread isB instruction event access) :
    access.footprint.base.toNat=
      (if isB then warpRank p thread*768+512+8*((geometry p).threadId thread).lane.val
       else warpRank p thread*768+16*((geometry p).threadId thread).lane.val) := by
  rw [classified.2.2.2.2,shared_pointer_truncate_toNat]
  cases isB
  · exact shared_a_copy_value p thread hw
  · exact shared_b_copy_value p thread hw

theorem classified_copy_aligned (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (isB : Bool) (instruction : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (classified : SharedCopyWriteAt p thread isB instruction event access) :
    access.footprint.base.toNat%access.footprint.size=0 := by
  rw [classified.2.2.2.1,classified_copy_base_toNat p thread hw isB instruction event access classified]
  cases isB <;> simp only [Bool.false_eq_true,reduceIte] <;> omega

/-- The actual A16 and B8 destination regions are disjoint even for different
warps. This concerns the real byte pointers, not an invented row-sized read. -/
theorem classified_A_B_copy_intervals_disjoint (p : Params)
    (first second : ThreadCoord (geometry p)) (hw : p.warps≤32)
    (firstInstruction secondInstruction : Nat) (firstEvent secondEvent : Event SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstClass : SharedCopyWriteAt p first false firstInstruction firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second true secondInstruction secondEvent secondAccess) :
    firstAccess.footprint.base.toNat+firstAccess.footprint.size≤secondAccess.footprint.base.toNat ∨
      secondAccess.footprint.base.toNat+secondAccess.footprint.size≤firstAccess.footprint.base.toNat := by
  have firstBase:=classified_copy_base_toNat p first hw false firstInstruction firstEvent firstAccess firstClass
  have secondBase:=classified_copy_base_toNat p second hw true secondInstruction secondEvent secondAccess secondClass
  have firstSize : firstAccess.footprint.size=16:=firstClass.2.2.2.1
  have secondSize : secondAccess.footprint.size=8:=secondClass.2.2.2.1
  have firstLane:=((geometry p).threadId first).lane.isLt
  have secondLane:=((geometry p).threadId second).lane.isLt
  simp only [Bool.false_eq_true,reduceIte] at firstBase secondBase
  by_cases before : warpRank p first≤warpRank p second
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem classified_A_B_copy_no_overlap (p : Params)
    (first second : ThreadCoord (geometry p)) (hw : p.warps≤32)
    (firstInstruction secondInstruction : Nat) (firstEvent secondEvent : Event SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstClass : SharedCopyWriteAt p first false firstInstruction firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second true secondInstruction secondEvent secondAccess) :
    ¬firstAccess.footprint.overlap secondAccess.footprint := by
  intro overlap
  obtain ⟨address,firstByte,secondByte⟩:=overlap
  rcases classified_A_B_copy_intervals_disjoint p first second hw firstInstruction secondInstruction
    firstEvent secondEvent firstAccess secondAccess firstClass secondClass with before | after <;>
    (have firstBounds:=firstByte.2;have secondBounds:=secondByte.2;omega)

#print axioms classified_copy_aligned
#print axioms classified_A_B_copy_no_overlap
end AmpereTiledMatmul.Verification
