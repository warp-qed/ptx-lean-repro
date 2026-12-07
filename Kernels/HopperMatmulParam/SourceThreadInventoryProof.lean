import Kernels.HopperMatmulParam.SourceCopyPhaseAcquireProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Actual source projections on one complete launched thread. This is
derived proof metadata, never a CandidateConstraints or numerical Pre field. -/
structure SourceThreadInventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (thread : ThreadCoord (geometry p)) where
  log : List SourceIteration
  trace : SourceIterationTrace p.slices 0 log
  actual : ∀ iteration∈log,SourceMapControlIteration p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) iteration
  cta : ∀ returning,sourceCtaPoints returning (e.execution.finalState thread).events=
    [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
      log.map (fun iteration=>sourceCtaPoint p thread iteration.2)
  wgmma : sourceWgmmaPoints (e.execution.finalState thread).events=
    log.map (fun iteration=>sourceComputePoint p thread (iteration.1,iteration.2-3))

theorem graph_source_thread_inventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread)) :
    Nonempty (SourceThreadInventory p profile initial e thread) := by
  obtain ⟨log,trace,actual,cta,wgmma,arrivals⟩:=
    graph_original_pre_map_control_log p profile initial a b pre e admitted complete w thread snapshot
  have recovered:=snapshot.entry.fixed_inputs p initial profile a b pre thread (e.execution.oracle thread)
  have original : snapshot.entry.tripCount=p.slices:=recovered.2.2.2
  refine ⟨⟨log,by simpa only [original] using trace,by simpa only [original] using actual,?_,?_⟩⟩
  · intro returning
    change sourceCtaPoints returning (runState p profile initial thread (e.execution.oracle thread)
      (e.execution.steps thread)).events=_
    rw [snapshot.completedRun]
    exact cta returning
  · change sourceWgmmaPoints (runState p profile initial thread (e.execution.oracle thread)
      (e.execution.steps thread)).events=_
    rw [snapshot.completedRun]
    exact wgmma

theorem SourceThreadInventory.counter_present
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {thread : ThreadCoord (geometry p)}
    (inventory : SourceThreadInventory p profile initial e thread)
    (positive : 0 < p.slices.toNat) (counter : BitVec 32) (before : counter.toNat < p.slices.toNat) :
    ∃ clock,(counter,clock)∈inventory.log := by
  have length:=inventory.trace.from_zero_length
  rw [max_eq_right (show 1 ≤ p.slices.toNat by omega)] at length
  have inside : counter.toNat < inventory.log.length := by omega
  let clock:=(inventory.log[counter.toNat]'inside).2
  have word : (inventory.log[counter.toNat]'inside).1=counter :=
    BitVec.eq_of_toNat_eq (inventory.trace.from_zero_counter_at counter.toNat inside)
  have entry : inventory.log[counter.toNat]'inside=(counter,clock):=Prod.ext word rfl
  refine ⟨clock,?_⟩
  rw [←entry]
  exact List.mem_iff_getElem?.mpr ⟨counter.toNat,List.getElem?_eq_getElem inside⟩

theorem source_thread_successful_wait
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (inventory : SourceThreadInventory p profile initial e thread)
    (counter : BitVec 32) (before : counter.toNat < p.slices.toNat) :
    ∃ clock waitId waitClock waitIndex,
      (counter,clock)∈inventory.log ∧
      (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock) ∧
      waitClock+10=clock ∧
      ExecutionGraph.mbarrierPosition w.mbarriers (stageObject (stageIndex counter)) waitIndex waitId ∧
      w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  have positive : 0 < p.slices.toNat := by have bound:=pre.atLeastTwoSlices;omega
  obtain ⟨clock,inLog⟩:=inventory.counter_present positive counter before
  have control:=SourceMapControlIteration.to_source_control p initial profile thread
    (e.execution.oracle thread) p.slices (producerFlag p thread) (counter,clock) (inventory.actual _ inLog)
  obtain ⟨waitId,waitClock,waitHere,waitRecord,difference⟩:=
    SourceControlIteration.successful_wait_graph p profile initial e w admitted complete
      thread p.slices (producerFlag p thread) (counter,clock) control
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers waitId
    (successfulAcquireRecord p thread counter) waitRecord
  have expectedLayout : (w.graph e).layout (successfulAcquireRecord p thread counter).address=
      some (stageObject (stageIndex counter)) :=barrier_object_layout p initial thread (stageIndex counter)
  have same:=Option.some.inj (layout.symm.trans expectedLayout)
  subst object
  exact ⟨clock,waitId,waitClock,index,inLog,waitHere,difference,position,
    source_consumer_inventory_wait_phase p profile initial a b pre e w constraints admitted complete
      thread snapshot producerSnapshot inventory.log inventory.trace (inventory.cta false)
        counter clock inLog waitId waitClock waitHere difference⟩

#print axioms graph_source_thread_inventory
#print axioms source_thread_successful_wait
end HopperMatmulParam
