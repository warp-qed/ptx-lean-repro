import Common.Proof.Execution.Collectives.MBarrierCountFrameRules
import Common.Proof.Execution.Collectives.MBarrierLifeDataRules
import Common.PTX.MemoryModel.Protocols.MBarrierProtocol

namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Raw count updates change count/report fields, never the primary phase.
The successful finish below is the only place an update can advance it. -/
theorem MBarrierCounts.raw_update_primary_frame (state result : MBarrierCounts)
    (operation : MBarrierCountUpdate) (flag : Bool)
    (success : state.rawUpdate operation=.ok (result,flag)) :
    result.primary=state.primary := by
  cases operation with
  | arrive count drop tx noComplete=>
    cases drop with
    | false=>
      obtain ⟨valid,pending,equal,flagEq⟩:=
        MBarrierCounts.raw_arrive_without_drop_data state result count tx noComplete flag success
      rw [equal]
    | true=>
      by_cases valid : state.valid
      · by_cases underflow : count>state.pending
        · simp [rawUpdate,valid,underflow,throw,throwThe,bind,Except.bind] at success
        · by_cases last : count≥state.expected
          · simp [rawUpdate,valid,underflow,last,throw,throwThe,bind,Except.bind] at success
          · by_cases tooLarge : (tx:Int)>mbarrierTransactionLimit
            · simp [rawUpdate,valid,underflow,last,tooLarge,throw,throwThe,bind,Except.bind] at success
            · have equal :
                  ({state with expected:=state.expected-count,pending:=state.pending-count,transactions:=state.transactions+tx},noComplete)=(result,flag) := by
                simpa [rawUpdate,valid,underflow,last,tooLarge,pure,Except.pure,bind,Except.bind] using success
              exact (congrArg MBarrierCounts.primary (Prod.mk.inj equal).1).symm
      · simp [rawUpdate,valid,throw,throwThe,bind,Except.bind] at success
  | completeTx count=>
    obtain ⟨valid,equal,flagEq⟩:=MBarrierCounts.raw_complete_tx_data state result count flag success
    rw [equal]
  | expectTx count=>
    by_cases valid : state.valid
    · by_cases tooLarge : (count:Int)>mbarrierTransactionLimit
      · simp [rawUpdate,valid,tooLarge,throw,throwThe,bind,Except.bind] at success
      · have equal : ({state with transactions:=state.transactions+count},false)=(result,flag) := by
          simpa [rawUpdate,valid,tooLarge,pure,Except.pure,bind,Except.bind] using success
        exact (congrArg MBarrierCounts.primary (Prod.mk.inj equal).1).symm
    · simp [rawUpdate,valid,throw,throwThe,bind,Except.bind] at success
  | expectArrival count=>
    by_cases valid : state.valid
    · have equal : ({state with pending:=state.pending+count},false)=(result,flag) := by
        simpa [rawUpdate,valid,pure,Except.pure,bind,Except.bind] using success
      exact (congrArg MBarrierCounts.primary (Prod.mk.inj equal).1).symm
    · simp [rawUpdate,valid,throw,throwThe,bind,Except.bind] at success

theorem MBarrierCounts.update_primary_mono (state result : MBarrierCounts)
    (operation : MBarrierCountUpdate) (success : state.update operation=.ok result) :
    state.primary ≤ result.primary := by
  obtain ⟨middle,flag,raw,finished⟩:=MBarrierCounts.update_data state result operation success
  have frame:=MBarrierCounts.raw_update_primary_frame state middle operation flag raw
  rcases MBarrierCounts.finish_cases middle result flag finished with kept | ⟨complete,advanced⟩
  · rw [kept,frame]
  · rw [advanced]
    change state.primary ≤ middle.primary+1
    omega

/-- An initialized opaque object retains an active count state and cannot
decrease its primary phase unless its lifetime is invalidated. No ordinary
memory order or successful-wait result is assumed by this fact. -/
theorem MBarrierLife.apply_active_primary_mono
    (life next : MBarrierLife) (selected : Nat) (operation : MBarrierOperation)
    (before : MBarrierCounts) (active : life.active=some before)
    (notInvalidated : operation≠.invalidate)
    (success : life.apply selected operation=.ok next) :
    ∃ after : MBarrierCounts,next.active=some after ∧ before.primary ≤ after.primary := by
  cases operation with
  | «initialize» layout count=>
    simp [MBarrierLife.apply,active,throw,throwThe] at success
  | invalidate=>exact False.elim (notInvalidated rfl)
  | update update token=>
    obtain ⟨state,result,old,updated,new⟩:=MBarrierLife.apply_update_data
      life next selected update token success
    have equal:=Option.some.inj (old.symm.trans active)
    subst state
    exact ⟨result,new,MBarrierCounts.update_primary_mono before result update updated⟩
  | wait wait=>
    obtain ⟨state,old,checked,equal⟩:=MBarrierLife.apply_wait_state life next selected wait success
    rw [equal]
    exact ⟨before,active,Nat.le_refl _⟩

namespace ExecutionGraph
universe u
variable {Byte : Type u}

/-- Primary monotonicity is derived only over the history prefixes actually
constrained by the original protocol. States beyond history length remain
unconstrained; invalidated lifetimes are deliberately outside the premise. -/
theorem MBarrierProtocol.active_primary_ordered
    (graph : ExecutionGraph Byte) (matching : MBarrierMatching)
    (rules : graph.MBarrierProtocol matching)
    (noInvalidate : ∀ id record,graph.mbarrier? id=some record → record.operation≠.invalidate)
    (object : PhysicalByte) (first last : Nat) (ordered : first ≤ last)
    (bound : last ≤ (matching.history object).length)
    (before : MBarrierCounts) (active : (matching.state object first).active=some before) :
    ∃ after : MBarrierCounts,(matching.state object last).active=some after ∧
      before.primary ≤ after.primary := by
  have extend : ∀ gap,first+gap ≤ (matching.history object).length →
      ∃ after : MBarrierCounts,(matching.state object (first+gap)).active=some after ∧
        before.primary ≤ after.primary := by
    intro gap
    induction gap with
    | zero=>
      intro inside
      exact ⟨before,by simpa using active,Nat.le_refl _⟩
    | succ gap ih=>
      intro inside
      obtain ⟨state,stateActive,earlier⟩:=ih (by omega)
      have positionBound : first+gap < (matching.history object).length := by omega
      let id:=(matching.history object)[first+gap]'positionBound
      have position : mbarrierPosition matching object (first+gap) id :=
        List.getElem?_eq_getElem positionBound
      obtain ⟨record,found,layout,qualifiers⟩:=rules.entries object (first+gap) id position
      have transition:=rules.transition object (first+gap) id record position found
      obtain ⟨result,new,step⟩:=MBarrierLife.apply_active_primary_mono
        (matching.state object (first+gap)) (matching.state object (first+gap+1))
        (matching.selectedPhase id) record.operation state stateActive
        (noInvalidate id record found) transition
      exact ⟨result,by simpa only [Nat.add_assoc] using new,earlier.trans step⟩
  have result:=extend (last-first) (by omega)
  simpa only [Nat.add_sub_of_le ordered] using result

#print axioms MBarrierProtocol.active_primary_ordered
end ExecutionGraph
#print axioms MBarrierCounts.raw_update_primary_frame
#print axioms MBarrierCounts.update_primary_mono
#print axioms MBarrierLife.apply_active_primary_mono
end PTX.Model
