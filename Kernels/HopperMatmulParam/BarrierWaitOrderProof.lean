import Common.Proof.Execution.Collectives.MBarrierPhaseOrderRules
import Kernels.HopperMatmulParam.AllBarrierGraphProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Source-ordered successful primary waits on the same actual object
cannot select decreasing phases. This uses only constrained valid history
prefixes and the source-derived absence of invalidation. -/
theorem graph_successful_primary_waits_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (first last a b : Nat) (ra rb : MBarrierRecord)
    (wa wb : MBarrierWaitRecord)
    (positionA : ExecutionGraph.mbarrierPosition w.mbarriers object first a)
    (positionB : ExecutionGraph.mbarrierPosition w.mbarriers object last b)
    (foundA : (w.graph e).mbarrier? a=some ra) (foundB : (w.graph e).mbarrier? b=some rb)
    (operationA : ra.operation=.wait wa) (operationB : rb.operation=.wait wb)
    (primaryA : wa.phaseKind=.primary) (primaryB : wb.phaseKind=.primary)
    (successA : wa.success=true) (successB : wb.success=true)
    (sourceBefore : (w.graph e).po a b) :
    w.mbarriers.selectedPhase a ≤ w.mbarriers.selectedPhase b := by
  have ordered:=constraints.mbarriers.programOrder object first last a b positionA positionB sourceBefore
  have bound : last ≤ (w.mbarriers.history object).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp positionB).1
  have transitionA:=constraints.mbarriers.transition object first a ra positionA foundA
  have transitionB:=constraints.mbarriers.transition object last b rb positionB foundB
  rw [operationA] at transitionA
  rw [operationB] at transitionB
  obtain ⟨stateA,activeA,checkedA,nextA⟩:=MBarrierLife.apply_wait_state _ _ _ wa transitionA
  obtain ⟨stateB,activeB,checkedB,nextB⟩:=MBarrierLife.apply_wait_state _ _ _ wb transitionB
  have selectedA:=MBarrierLife.successful_primary_wait_precedes_current
    _ stateA (w.mbarriers.selectedPhase a) wa primaryA successA checkedA
  have selectedB:=MBarrierLife.successful_primary_wait_precedes_current
    _ stateB (w.mbarriers.selectedPhase b) wb primaryB successB checkedB
  obtain ⟨after,activeAfter,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial matrixA matrixB pre e w complete)
    object first last (by omega) bound stateA activeA
  have same:=Option.some.inj (activeAfter.symm.trans activeB)
  subst after
  omega

theorem graph_successful_primary_wait_parity
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord) (parity : BitVec 32)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).mbarrier? id=some record)
    (operation : record.operation=.wait ⟨.primary,.parity parity,true,none⟩) :
    parity.toNat%2=w.mbarriers.selectedPhase id%2 := by
  have transition:=constraints.mbarriers.transition object index id record position found
  rw [operation] at transition
  obtain ⟨state,active,checked,next⟩:=MBarrierLife.apply_wait_state _ _ _
    ⟨.primary,.parity parity,true,none⟩ transition
  have valid:=(MBarrierLife.primary_wait_check_result _ state (w.mbarriers.selectedPhase id)
    ⟨.primary,.parity parity,true,none⟩ rfl checked).1
  simpa only [MBarrierWaitRecord.targetParityValid,beq_iff_eq] using valid

/-- Opposite requested parities plus source order force at least one real
primary-phase advance. Parity alone, without this history argument, does not
identify a tile generation. -/
theorem graph_source_ordered_successful_parity_waits_advance
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (first last a b : Nat) (ra rb : MBarrierRecord)
    (parityA parityB : BitVec 32)
    (positionA : ExecutionGraph.mbarrierPosition w.mbarriers object first a)
    (positionB : ExecutionGraph.mbarrierPosition w.mbarriers object last b)
    (foundA : (w.graph e).mbarrier? a=some ra) (foundB : (w.graph e).mbarrier? b=some rb)
    (operationA : ra.operation=.wait ⟨.primary,.parity parityA,true,none⟩)
    (operationB : rb.operation=.wait ⟨.primary,.parity parityB,true,none⟩)
    (different : parityA.toNat%2≠parityB.toNat%2)
    (sourceBefore : (w.graph e).po a b) :
    w.mbarriers.selectedPhase a+1 ≤ w.mbarriers.selectedPhase b := by
  have ordered:=graph_successful_primary_waits_ordered p profile initial matrixA matrixB pre e w constraints complete
    object first last a b ra rb ⟨.primary,.parity parityA,true,none⟩
    ⟨.primary,.parity parityB,true,none⟩ positionA positionB foundA foundB operationA operationB
    rfl rfl rfl rfl sourceBefore
  have parityFirst:=graph_successful_primary_wait_parity p profile initial e w constraints
    object first a ra parityA positionA foundA operationA
  have parityLast:=graph_successful_primary_wait_parity p profile initial e w constraints
    object last b rb parityB positionB foundB operationB
  have notSame : w.mbarriers.selectedPhase a≠w.mbarriers.selectedPhase b := by
    intro same
    exact different (parityFirst.trans ((congrArg (fun value=>value%2) same).trans parityLast.symm))
  omega

#print axioms graph_successful_primary_waits_ordered
#print axioms graph_successful_primary_wait_parity
#print axioms graph_source_ordered_successful_parity_waits_advance
end HopperMatmulParam
