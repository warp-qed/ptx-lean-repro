import Kernels.HopperMatmulParam.SourceCopyPhaseOwnershipProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem inventory_counter_present
    {tripCount : BitVec 32} {log : List SourceIteration}
    (tests : SourceIterationTrace tripCount 0 log) (positive : 0 < tripCount.toNat)
    (counter : BitVec 32) (before : counter.toNat < tripCount.toNat) :
    ∃ clock,(counter,clock)∈log := by
  have length:=tests.from_zero_length
  rw [max_eq_right (show 1 ≤ tripCount.toNat by omega)] at length
  have inside : counter.toNat < log.length := by omega
  let clock:=(log[counter.toNat]'inside).2
  have word : (log[counter.toNat]'inside).1=counter :=
    BitVec.eq_of_toNat_eq (tests.from_zero_counter_at counter.toNat inside)
  have entry : log[counter.toNat]'inside=(counter,clock):=Prod.ext word rfl
  refine ⟨clock,?_⟩
  rw [←entry]
  exact List.mem_iff_getElem?.mpr ⟨counter.toNat,List.getElem?_eq_getElem inside⟩

theorem source_copy_site_tile_bound
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log) :
    site.1 < p.slices.toNat := by
  have keys:=generation_copy_site_keys p (coord p 0) p.slices inventory.log inventory.trace
    pre.atLeastTwoSlices (pre_slice_bound p initial a b pre)
  have inKeys : (site.1,site.2.1)∈
      (generationCopySiteLog p (coord p 0) p.slices inventory.log).map
        (fun value=>(value.1,value.2.1)) := List.mem_map.mpr ⟨site,member,rfl⟩
  rw [keys] at inKeys
  obtain ⟨tile,inRange,pair⟩:=List.mem_flatMap.mp inKeys
  have tileEq : site.1=tile := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pair
    rcases pair with equal | equal <;> exact congrArg Prod.fst equal
  rw [tileEq]
  simpa only [Nat.zero_add] using (List.mem_range'_1.mp inRange).2

/-- The source's real successful producer wait reaches the required completed
phase for every actual source copy. This discharges the reachability premise
of the budget theorem from Complete and the original Pre. -/
theorem source_copy_completed_phase_reached
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log) :
    ∃ (index : Nat) (state : MBarrierCounts),
      index ≤ (w.mbarriers.history (stageObject (generationStage site.1))).length ∧
      (w.mbarriers.state (stageObject (generationStage site.1)) index).active=some state ∧
      state.primary=site.1/2+1 := by
  have tileBound:=source_copy_site_tile_bound p profile initial a b pre e w inventory site member
  let counter:=BitVec.ofNat 32 site.1
  have word : counter.toNat=site.1 := by
    change site.1%4294967296=site.1
    apply Nat.mod_eq_of_lt
    have range:=p.slices.isLt
    omega
  have positive : 0 < p.slices.toNat := by have h:=pre.atLeastTwoSlices;omega
  obtain ⟨clock,inLog⟩:=inventory_counter_present inventory.trace positive counter (by omega)
  have control:=SourceMapControlIteration.to_source_control p initial profile (coord p 0)
    (e.execution.oracle (coord p 0)) p.slices true (counter,clock) (inventory.actual _ inLog)
  obtain ⟨waitId,waitClock,waitHere,waitRecord,difference⟩:=
    SourceControlIteration.successful_wait_graph p profile initial e w admitted complete
      (coord p 0) p.slices true (counter,clock) control
  have selected:=source_inventory_wait_phase p profile initial a b pre e w constraints admitted
    complete snapshot inventory.log inventory.trace inventory.cta counter clock inLog
      waitId waitClock waitHere difference
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers waitId
    (successfulAcquireRecord p (coord p 0) counter) waitRecord
  have expectedLayout : (w.graph e).layout
      (successfulAcquireRecord p (coord p 0) counter).address=
        some (stageObject (stageIndex counter)) :=
    barrier_object_layout p initial (coord p 0) (stageIndex counter)
  have objectEq:=Option.some.inj (layout.symm.trans expectedLayout)
  subst object
  have transition:=constraints.mbarriers.transition (stageObject (stageIndex counter))
    index waitId (successfulAcquireRecord p (coord p 0) counter) position waitRecord
  change (w.mbarriers.state (stageObject (stageIndex counter)) index).apply
    (w.mbarriers.selectedPhase waitId)
    (.wait ⟨.primary,.parity (phaseWord counter),true,none⟩)=_ at transition
  obtain ⟨state,active,checked,next⟩:=MBarrierLife.apply_wait_state _ _ _
    ⟨.primary,.parity (phaseWord counter),true,none⟩ transition
  have reached:=MBarrierLife.successful_primary_wait_precedes_current _ state
    (w.mbarriers.selectedPhase waitId) ⟨.primary,.parity (phaseWord counter),true,none⟩ rfl rfl checked
  have stage : stageIndex counter=generationStage site.1 := by
    apply Fin.ext
    change counter.toNat%2=site.1%2
    rw [word]
  have bound : index ≤ (w.mbarriers.history (stageObject (stageIndex counter))).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp position).1
  rw [stage] at active bound
  exact ⟨index,state,bound,active,by rw [selected,word] at reached;omega⟩

/-- Universal phase ownership on the original Pre and the SAME candidate.
No extra phase enrollment, correct Oracle, scheduling, or data assumptions. -/
theorem source_copy_completion_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (issue completion completionIndex : Nat) (state : MBarrierCounts)
    (issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (generationStage site.1)) completionIndex completion)
    (active : (w.mbarriers.state (stageObject (generationStage site.1))
      completionIndex).active=some state) :
    state.primary=site.1/2 := by
  obtain ⟨reachedIndex,reachedState,bound,reachedActive,reachedPhase⟩:=
    source_copy_completed_phase_reached p profile initial a b pre e w constraints admitted
      complete snapshot inventory site member
  exact source_copy_completion_phase_of_completed_phase p profile initial a b pre e w
    constraints admitted complete snapshot inventory site member issue completion completionIndex
    state issueEvent own position active reachedIndex reachedState bound reachedActive reachedPhase

#print axioms source_copy_site_tile_bound
#print axioms source_copy_completed_phase_reached
#print axioms source_copy_completion_phase
end HopperMatmulParam
