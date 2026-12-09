import Common.Proof.Execution.Collectives.MBarrierPrimaryBoundaryRules
import Kernels.HopperMatmulParam.BarrierTransactionBalanceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Reaching a completed primary phase entails a real earlier opaque-history
boundary with zero transactions and restored single arrival count. The
boundary is recovered from actual transitions; it is not a new schedule or
a presumed association between source copies and phases. -/
theorem graph_completed_primary_boundary
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (phase last : Nat)
    (bound : last≤(w.mbarriers.history object).length)
    (current : MBarrierCounts) (active : (w.mbarriers.state object last).active=some current)
    (above : phase+1≤current.primary) :
    ∃ (boundary : Nat) (state : MBarrierCounts),
      boundary ≤ last ∧ (w.mbarriers.state object boundary).active=some state ∧
      state.primary=phase+1 ∧ state.pending=1 ∧ state.transactions=0 ∧
          ∃ previous : MBarrierCounts, 0 < boundary ∧
            (w.mbarriers.state object (boundary-1)).active=some previous ∧
            previous.primary=phase := by
  have reach : ∀ last,last≤(w.mbarriers.history object).length →
      ∀ current : MBarrierCounts,(w.mbarriers.state object last).active=some current →
        phase+1≤current.primary →
        ∃ (boundary : Nat) (state : MBarrierCounts),
          boundary ≤ last ∧ (w.mbarriers.state object boundary).active=some state ∧
          state.primary=phase+1 ∧ state.pending=1 ∧ state.transactions=0 ∧
          ∃ previous : MBarrierCounts, 0 < boundary ∧
            (w.mbarriers.state object (boundary-1)).active=some previous ∧
            previous.primary=phase := by
    intro index
    induction index with
    | zero=>
      intro inside current active above
      rw [constraints.mbarriers.initial object] at active
      cases active
    | succ index ih=>
      intro inside current active above
      have oldInside : index < (w.mbarriers.history object).length := by omega
      let id:=(w.mbarriers.history object)[index]'oldInside
      have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
        List.getElem?_eq_getElem oldInside
      obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
      have transition:=constraints.mbarriers.transition object index id record position found
      have earlier (before : MBarrierCounts)
          (beforeActive : (w.mbarriers.state object index).active=some before)
          (beforeAbove : phase+1≤before.primary) :
          ∃ (boundary : Nat) (state : MBarrierCounts),
            boundary ≤ index+1 ∧ (w.mbarriers.state object boundary).active=some state ∧
            state.primary=phase+1 ∧ state.pending=1 ∧ state.transactions=0 ∧
          ∃ previous : MBarrierCounts, 0 < boundary ∧
            (w.mbarriers.state object (boundary-1)).active=some previous ∧
            previous.primary=phase := by
        obtain ⟨boundary,state,limit,stateActive,number,pending,transactions,entry⟩:=
          ih (by omega) before beforeActive beforeAbove
        exact ⟨boundary,state,by omega,stateActive,number,pending,transactions,entry⟩
      have updated (update : MBarrierCountUpdate)
          (operation : record.operation=.update update none) :
          ∃ (boundary : Nat) (state : MBarrierCounts),
            boundary ≤ index+1 ∧ (w.mbarriers.state object boundary).active=some state ∧
            state.primary=phase+1 ∧ state.pending=1 ∧ state.transactions=0 ∧
          ∃ previous : MBarrierCounts, 0 < boundary ∧
            (w.mbarriers.state object (boundary-1)).active=some previous ∧
            previous.primary=phase := by
        have changed:=transition
        rw [operation] at changed
        obtain ⟨before,result,beforeActive,success,nextActive⟩:=MBarrierLife.apply_update_data
          _ _ (w.mbarriers.selectedPhase id) update none changed
        have resultEq:=Option.some.inj (nextActive.symm.trans active)
        subst result
        rcases MBarrierCounts.update_primary_cases before current update success with kept | advanced
        · apply earlier before beforeActive
          omega
        · by_cases oldEnough : phase+1≤before.primary
          · exact earlier before beforeActive oldEnough
          · have exactPhase : current.primary=phase+1 := by omega
            have historyCounts:=graph_barrier_history_count_invariant p profile initial a b pre
              e w constraints complete object (index+1) inside
            have counts : BarrierCountInvariant
                (barrierHistoryArrivals (w.graph e) w.mbarriers object (index+1)) current := by
              simpa only [BarrierHistoryCountInvariant,active] using historyCounts
            have expected : current.expected=1:=counts.2.1
            exact ⟨index+1,current,Nat.le_refl _,active,exactPhase,
              advanced.2.2.trans expected,advanced.2.1, before,by omega,by simpa using beforeActive,by omega⟩
      rcases graph_mbarrier_record_shape p profile initial a b pre e w complete id record found with
        ⟨thread,point,here,shape⟩ | completion
      · cases shape with
        | «initialize» stage producer identity=>
          obtain ⟨state,old,initialized,nextActive⟩:=MBarrierLife.apply_initialize_data
            _ _ (w.mbarriers.selectedPhase id) .v0 1 transition
          have known : MBarrierCounts.initialize .v0 1=.ok ⟨.v0,0,0,1,1,0,false,0⟩:=rfl
          have stateEq:=Except.ok.inj (initialized.symm.trans known)
          have resultEq:=Option.some.inj (nextActive.symm.trans active)
          rw [←resultEq,stateEq] at above
          change phase+1≤0 at above
          omega
        | arrive stage producer identity=>
          exact updated (.arrive 1 false 2304 false) rfl
        | wait counter success=>
          obtain ⟨state,old,checked,nextEq⟩:=MBarrierLife.apply_wait_state
            _ _ (w.mbarriers.selectedPhase id) _ transition
          rw [nextEq] at active
          exact earlier current active above
      · obtain ⟨bytes,operation,semantics,scope⟩:=completion
        exact updated (.completeTx bytes) operation
  exact reach last bound current active above

#print axioms graph_completed_primary_boundary
end HopperMatmulParam
