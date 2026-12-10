import Common.Proof.Composition.SequentialCompletionOrderRules

namespace PTX.Model.SequentialTrace
set_option autoImplicit false
variable {stages : List SequentialStage} {initial final : InitialMemory}

theorem offset_next (trace : SequentialTrace stages initial final)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[stage]?=some snapshot) :
    trace.offset (stage+1)=trace.offset stage+snapshot.events.length := by
  induction trace generalizing stage snapshot with
  | nil memory=>simp [snapshots] at found
  | @cons first rest incoming outgoing head nextIncoming tail ih=>
    cases stage with
    | zero=>
      simp only [snapshots,List.getElem?_cons_zero,Option.some.injEq] at found
      subst snapshot
      cases tail <;> simp [offset,SequentialSnapshot.events]
    | succ stage=>
      simp only [snapshots,List.getElem?_cons_succ] at found
      change head.events.length+tail.offset (stage+1)=
        (head.events.length+tail.offset stage)+snapshot.events.length
      rw [ih stage snapshot found,Nat.add_assoc]

/-- Stage concatenation supplies a strictly increasing index measure for
already-established adjacent API/output-cut edges. It does not declare
arbitrary earlier events causally ordered. -/
theorem adjacent_indices_forward (trace : SequentialTrace stages initial final)
    (first last : Nat) (left right : SequentialLocatedEvent)
    (leftFound : trace.locate first=some left) (rightFound : trace.locate last=some right)
    (adjacent : left.stage+1=right.stage) : first<last := by
  have leftIndex:=trace.locate_eventIndex first left leftFound
  have rightIndex:=trace.locate_eventIndex last right rightFound
  have next:=offset_next trace left.stage left.snapshot
    (trace.locate_snapshot first left leftFound)
  have bound:=left.localId.isLt
  change trace.offset left.stage+left.localId.val=first at leftIndex
  change trace.offset right.stage+right.localId.val=last at rightIndex
  rw [adjacent] at next
  omega

theorem api_forward (trace : SequentialTrace stages initial final) :
    ∀ first last,trace.apiSW first last → first<last := by
  rintro first last ⟨left,right,leftFound,rightFound,adjacent,_⟩
  exact adjacent_indices_forward trace first last left right leftFound rightFound adjacent

theorem output_cut_forward (trace : SequentialTrace stages initial final) :
    ∀ first last,trace.outputCutSW first last → first<last := by
  rintro first last ⟨left,right,address,leftFound,rightFound,adjacent,_⟩
  exact adjacent_indices_forward trace first last left right leftFound rightFound adjacent

#print axioms offset_next
#print axioms adjacent_indices_forward
#print axioms api_forward
#print axioms output_cut_forward
end PTX.Model.SequentialTrace
