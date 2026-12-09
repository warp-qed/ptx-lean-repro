import Common.PTX.MemoryModel.Protocols.Barrier
import Mathlib.Data.List.Perm.Subperm

namespace PTX.Model
namespace ExecutionGraph

/-- Finite full-CTA generation sequences cannot use the exit exemption to
differ when both threads make the same number of arrivals. The alternatives
are precisely generation membership or all arrivals strictly preceding it;
no dense or zero-based generation numbering is required. -/
theorem barrier_generation_lists_equal
    (first second : List Nat)
    (firstOrder : first.Pairwise (· < ·)) (secondOrder : second.Pairwise (· < ·))
    (lengths : first.length=second.length)
    (firstReady : ∀ generation∈first,generation∈second ∨ ∀ other∈second,other<generation)
    (secondReady : ∀ generation∈second,generation∈first ∨ ∀ other∈first,other<generation) :
    first=second := by
  have firstNodup : first.Nodup:=firstOrder.imp (fun before=>Nat.ne_of_lt before)
  have secondNodup : second.Nodup:=secondOrder.imp (fun before=>Nat.ne_of_lt before)
  have members : ∀ generation,generation∈first ↔ generation∈second := by
    intro generation
    constructor
    · intro member
      by_contra absent
      have earlier:= (firstReady generation member).resolve_left absent
      have subset : second⊆first := by
        intro other here
        rcases secondReady other here with present | later
        · exact present
        · have before:=earlier other here
          have after:=later generation member
          omega
      obtain ⟨permuted,perm,sublist⟩:=List.subperm_iff.mp (secondNodup.subperm subset)
      have equalLength : second.length=permuted.length := by
        rw [perm.length_eq,lengths]
      have equal:=sublist.eq_of_length equalLength
      have whole : second.Perm first := by rw [equal];exact perm
      exact absent (whole.mem_iff.mpr member)
    · intro member
      by_contra absent
      have earlier:=(secondReady generation member).resolve_left absent
      have subset : first⊆second := by
        intro other here
        rcases firstReady other here with present | later
        · exact present
        · have before:=earlier other here
          have after:=later generation member
          omega
      obtain ⟨permuted,perm,sublist⟩:=List.subperm_iff.mp (firstNodup.subperm subset)
      have equalLength : first.length=permuted.length := by
        rw [perm.length_eq,lengths]
      have equal:=sublist.eq_of_length equalLength
      have whole : first.Perm second := by rw [equal];exact perm
      exact absent (whole.mem_iff.mpr member)
  have perm:=(List.perm_ext_iff_of_nodup firstNodup secondNodup).mpr members
  apply List.Perm.eq_of_pairwise _ firstOrder secondOrder perm
  intro a b aMember bMember forward backward
  exact False.elim (Nat.lt_asymm forward backward)

#print axioms barrier_generation_lists_equal
end ExecutionGraph
end PTX.Model
