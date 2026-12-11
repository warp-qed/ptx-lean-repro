import Common.Proof.Execution.Collectives.MBarrierLifeDataRules
import Common.PTX.MemoryModel.Protocols.MBarrierProtocol
namespace PTX.Model.ExecutionGraph
set_option maxHeartbeats 4000000

theorem MBarrierProtocol.position_index_unique {Byte : Type} (graph : ExecutionGraph Byte)
    (matching : MBarrierMatching) (rules : graph.MBarrierProtocol matching)
    (object : PhysicalByte) (first last id : Nat)
    (left : mbarrierPosition matching object first id)
    (right : mbarrierPosition matching object last id) : first=last := by
  obtain ⟨firstBound,firstValue⟩:=List.getElem?_eq_some_iff.mp left
  obtain ⟨lastBound,lastValue⟩:=List.getElem?_eq_some_iff.mp right
  by_contra different
  rcases Nat.lt_or_gt_of_ne different with before | after
  · have unequal:=(rules.uniqueHistory object).rel_getElem_of_lt firstBound lastBound before
    rw [firstValue,lastValue] at unequal
    exact unequal rfl
  · have unequal:=(rules.uniqueHistory object).rel_getElem_of_lt lastBound firstBound after
    rw [lastValue,firstValue] at unequal
    exact unequal rfl

/-- Accepted waits preserve the ENTIRE original lifecycle state,including
reports and epoch. This erases only actual wait transitions in a bounded
matching interval;no completion,initialization or update can be erased. -/
theorem MBarrierProtocol.wait_interval_state {Byte : Type} (graph : ExecutionGraph Byte)
    (matching : MBarrierMatching) (rules : graph.MBarrierProtocol matching)
    (object : PhysicalByte) (first last : Nat) (ordered : first≤last)
    (bound : last≤(matching.history object).length)
    (onlyWait : ∀ index,first ≤ index → index < last → ∀ id record,
      mbarrierPosition matching object index id → graph.mbarrier? id=some record →
      ∃ wait,record.operation=.wait wait) :
    matching.state object last=matching.state object first := by
  have extend : ∀ gap,first+gap≤last → matching.state object (first+gap)=matching.state object first := by
    intro gap
    induction gap with
    | zero=>intro _;simp
    | succ gap ih=>
      intro inside
      have previous:=ih (by omega)
      have indexBound : first+gap<(matching.history object).length:=by omega
      let id:=(matching.history object)[first+gap]'indexBound
      have position : mbarrierPosition matching object (first+gap) id:=List.getElem?_eq_getElem indexBound
      obtain ⟨record,found,_,_⟩:=rules.entries object (first+gap) id position
      obtain ⟨wait,operation⟩:=onlyWait (first+gap) (by omega) (by omega) id record position found
      have step:=rules.transition object (first+gap) id record position found
      rw [operation] at step
      obtain ⟨_,_,_,equal⟩:=MBarrierLife.apply_wait_state _ _ _ wait step
      simpa only [Nat.add_assoc] using equal.trans previous
  have result:=extend (last-first) (by omega)
  simpa only [Nat.add_sub_of_le ordered] using result

#print axioms MBarrierProtocol.position_index_unique
#print axioms MBarrierProtocol.wait_interval_state
end PTX.Model.ExecutionGraph
