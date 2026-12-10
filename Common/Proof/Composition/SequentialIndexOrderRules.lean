import Common.Proof.Composition.SequentialCutOrderRules

namespace PTX.Model.SequentialTrace
set_option autoImplicit false
variable {stages : List SequentialStage} {initial final : InitialMemory}

theorem offset_monotone (trace : SequentialTrace stages initial final)
    (first last : Nat) (ordered : first≤last) : trace.offset first≤trace.offset last := by
  induction trace generalizing first last with
  | nil memory=>simp [offset]
  | @cons stage rest incoming outgoing head nextIncoming tail ih=>
    cases first with
    | zero=>simp only [offset];omega
    | succ first=>
      cases last with
      | zero=>omega
      | succ last=>
        change head.events.length+tail.offset first≤head.events.length+tail.offset last
        exact Nat.add_le_add_left (ih first last (by omega)) head.events.length

theorem located_index_bounds (trace : SequentialTrace stages initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located) :
    trace.offset located.stage ≤ id ∧ id<trace.offset (located.stage+1) := by
  have index:=trace.locate_eventIndex id located found
  have next:=trace.offset_next located.stage located.snapshot (trace.locate_snapshot id located found)
  have bound:=located.localId.isLt
  change trace.offset located.stage+located.localId.val=id at index
  omega

theorem index_lt_of_stage_lt (trace : SequentialTrace stages initial final)
    (first last : Nat) (left right : SequentialLocatedEvent)
    (leftFound : trace.locate first=some left) (rightFound : trace.locate last=some right)
    (ordered : left.stage<right.stage) : first<last := by
  have leftBound:=trace.located_index_bounds first left leftFound
  have rightBound:=trace.located_index_bounds last right rightFound
  have between:=trace.offset_monotone (left.stage+1) right.stage (by omega)
  omega

/-- A numeric inequality is used only to recover where actual indexed
events lie. It does not create a program-order or causality edge. -/
theorem stage_le_of_index_le (trace : SequentialTrace stages initial final)
    (first last : Nat) (left right : SequentialLocatedEvent)
    (leftFound : trace.locate first=some left) (rightFound : trace.locate last=some right)
    (ordered : first≤last) : left.stage≤right.stage := by
  by_contra reversed
  have opposite:=trace.index_lt_of_stage_lt last first right left rightFound leftFound (by omega)
  omega

#print axioms offset_monotone
#print axioms located_index_bounds
#print axioms index_lt_of_stage_lt
#print axioms stage_le_of_index_le
end PTX.Model.SequentialTrace
