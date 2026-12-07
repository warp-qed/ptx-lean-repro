import Kernels.HopperMatmulParam.WitnessCopyPayloadValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Event-wise facts are retained while evaluating the actual TMA element
fold. The explicit cursor is the already-selected ordinary data stream;
no new execution order or Oracle restriction is added to the model. -/
theorem forward_element_fold_with_facts
    (step : (Nat×List (List (Event SymbolicByte))) → Nat →
      Except MachineFault (Nat×List (List (Event SymbolicByte))))
    (base count : Nat) (property : Event SymbolicByte → Prop)
    (each : ∀ index,index < count → ∀ reversed,∃ piece,
      step (base+index,reversed) index=.ok (base+index+1,piece::reversed) ∧
      ∀ event∈piece,property event) :
    ∃ reversed,(List.range count).foldlM step (base,[])=.ok (base+count,reversed) ∧
      ∀ event∈reversed.flatten,property event := by
  have history : ∀ length,length ≤ count → ∃ reversed,
      (List.range length).foldlM step (base,[])=.ok (base+length,reversed) ∧
      ∀ event∈reversed.flatten,property event := by
    intro length bound
    induction length with
    | zero =>
      refine ⟨[],?_,?_⟩
      · simp [pure,Except.pure]
      · intro event member
        cases member
    | succ length ih =>
      obtain ⟨reversed,previous,old⟩ := ih (by omega)
      obtain ⟨piece,actual,fresh⟩ := each length (by omega) reversed
      refine ⟨piece::reversed,?_,?_⟩
      · rw [List.range_succ,List.foldlM_append,previous]
        simp only [List.foldlM_cons,List.foldlM_nil,bind,pure,Except.bind,Except.pure,actual,Nat.add_assoc]
      · intro event member
        rw [List.flatten_cons] at member
        rcases List.mem_append.mp member with first | previous
        · exact fresh event first
        · exact old event previous
  exact history count (Nat.le_refl _)

#print axioms forward_element_fold_with_facts
end HopperMatmulParam.Witness
