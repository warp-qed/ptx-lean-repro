import Common.Proof.Values.FiniteRules

namespace PTX.Model

theorem finRange_values (count : Nat) :
    (List.finRange count).map Fin.val=List.range count := by
  apply List.ext_getElem
  · simp
  · intro i first last
    simp

/-- Enumerating consecutive byte offsets by element/byte coordinates visits
each byte exactly once, without using the byte values or any memory layout. -/
theorem finRange_flatMap_offsets (count width : Nat) :
    ((List.finRange count).flatMap fun i=>
      (List.finRange width).map fun j=>width*i.val+j.val)=List.range (width*count) := by
  induction count with
  | zero=>simp
  | succ count ih=>
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_map]
    simp only [List.flatMap_singleton,Fin.val_castSucc,Fin.val_last]
    rw [ih]
    have last : (List.finRange width).map (fun j=>width*count+j.val)=
        (List.range width).map (fun j=>width*count+j) := by
      rw [←finRange_values width,List.map_map]
      rfl
    rw [last,←List.range_add,Nat.mul_succ]

/-- The length of an actual concatenated array with a uniform element extent. -/
theorem finRange_flatMap_uniform_length {α : Type} (count width : Nat)
    (elements : Fin count → List α) (lengths : ∀ i,(elements i).length=width) :
    ((List.finRange count).flatMap elements).length=width*count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.length_append,lengths 0,
      ih (fun i=>elements i.succ) (fun i=>lengths i.succ)]
    simp only [Nat.mul_succ]
    omega

/-- Selecting one element from a byte array uses its actual contiguous
sublist, including arbitrary array length and zero-width elements. -/
theorem finRange_flatMap_uniform_slice {α : Type} (count width : Nat)
    (elements : Fin count → List α) (lengths : ∀ i,(elements i).length=width)
    (i : Fin count) :
    (((List.finRange count).flatMap elements).drop (width*i.val)).take width=elements i := by
  induction count with
  | zero=>exact Fin.elim0 i
  | succ count ih=>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [Fin.val_zero,Nat.mul_zero,List.drop_zero]
      rw [←lengths 0,List.take_append_length]
    · have offset : width*j.succ.val=(elements 0).length+width*j.val := by
        rw [lengths 0]
        simp only [Fin.val_succ,Nat.mul_succ]
        omega
      rw [offset,List.drop_length_add_append]
      exact ih (fun i=>elements i.succ) (fun i=>lengths i.succ) j

#print axioms finRange_flatMap_uniform_length
#print axioms finRange_flatMap_uniform_slice
end PTX.Model
