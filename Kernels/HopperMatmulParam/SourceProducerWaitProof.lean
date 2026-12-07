import Kernels.HopperMatmulParam.SourceCopyOwnedHistoryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The complete source actually executes this producer acquire, retaining
the joint inventory clock and constrained object-history position. -/
theorem source_producer_wait
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (counter : BitVec 32) (before : counter.toNat < p.slices.toNat) :
    ∃ clock waitId waitClock waitIndex,
      (counter,clock)∈inventory.log ∧
      (w.graph e).event? waitId=some (successfulAcquireEvent p (coord p 0) counter waitClock) ∧
      waitClock+10=clock ∧
      ExecutionGraph.mbarrierPosition w.mbarriers (stageObject (stageIndex counter)) waitIndex waitId ∧
      w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  have length:=inventory.trace.from_zero_length
  have positive:=pre.atLeastTwoSlices
  rw [max_eq_right (show 1 ≤ p.slices.toNat by omega)] at length
  have inside : counter.toNat < inventory.log.length := by omega
  let clock:=(inventory.log[counter.toNat]'inside).2
  have word : (inventory.log[counter.toNat]'inside).1=counter :=
    BitVec.eq_of_toNat_eq (inventory.trace.from_zero_counter_at counter.toNat inside)
  have entry : inventory.log[counter.toNat]'inside=(counter,clock):=Prod.ext word rfl
  have inLog : (counter,clock)∈inventory.log := by
    rw [←entry]
    exact List.mem_iff_getElem?.mpr ⟨counter.toNat,List.getElem?_eq_getElem inside⟩
  have control:=SourceMapControlIteration.to_source_control p initial profile (coord p 0)
    (e.execution.oracle (coord p 0)) p.slices true (counter,clock) (inventory.actual _ inLog)
  obtain ⟨waitId,waitClock,waitHere,waitRecord,difference⟩:=
    SourceControlIteration.successful_wait_graph p profile initial e w admitted complete
      (coord p 0) p.slices true (counter,clock) control
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers waitId
    (successfulAcquireRecord p (coord p 0) counter) waitRecord
  have expectedLayout : (w.graph e).layout
      (successfulAcquireRecord p (coord p 0) counter).address=
        some (stageObject (stageIndex counter)) :=
    barrier_object_layout p initial (coord p 0) (stageIndex counter)
  have same:=Option.some.inj (layout.symm.trans expectedLayout)
  subst object
  exact ⟨clock,waitId,waitClock,index,inLog,waitHere,difference,position,
    source_inventory_wait_phase p profile initial a b pre e w constraints admitted complete
      snapshot inventory.log inventory.trace inventory.cta counter clock inLog waitId waitClock waitHere difference⟩

#print axioms source_producer_wait
end HopperMatmulParam
