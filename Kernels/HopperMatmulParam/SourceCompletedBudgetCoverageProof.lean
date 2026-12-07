import Kernels.HopperMatmulParam.SourceCompletionEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The actual completed prefix contains every source A/B copy through the
completed phase, exactly once. Coverage follows from positive byte weights,
source provenance, and the actual signed transaction ledger. -/
theorem source_completed_budget_covers_keys
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (stage : Fin 2) (phase boundary : Nat)
    (bound : boundary ≤ (w.mbarriers.history (stageObject stage)).length)
    (state previous : MBarrierCounts)
    (active : (w.mbarriers.state (stageObject stage) boundary).active=some state)
    (number : state.primary=phase+1) (pending : state.pending=1)
    (transactions : state.transactions=0)
    (previousActive : (w.mbarriers.state (stageObject stage) (boundary-1)).active=some previous)
    (previousPhase : previous.primary=phase) :
    ∀ key∈stageCopyKeys stage (phase+1),
      ∃ (completion : Nat) (entry : SourceCompletionEntry inventory completion),
        completion∈completedPrefixEvents (w.graph e) w.mbarriers (stageObject stage) boundary ∧
        (entry.site.1,entry.site.2.1)=key := by
  classical
  let events:=completedPrefixEvents (w.graph e) w.mbarriers (stageObject stage) boundary
  have existsEntry : ∀ id∈events,Nonempty (SourceCompletionEntry inventory id) := by
    intro id member
    obtain ⟨index,before,position,positive⟩:=completed_prefix_event_position
      (w.graph e) w.mbarriers (stageObject stage) boundary id member
    exact source_completion_entry_exists p profile initial a b pre e w complete inventory id positive
  let entry : ∀ id∈events,SourceCompletionEntry inventory id :=
    fun id member=>Classical.choice (existsEntry id member)
  let key : Nat → Nat×Fin 2:=fun id=>if member : id∈events then
    ((entry id member).site.1,(entry id member).site.2.1) else (0,0)
  have keyAt : ∀ id (member : id∈events),
      key id=((entry id member).site.1,(entry id member).site.2.1) := by
    intro id member
    simp only [key,dif_pos member]
  have injective : Set.InjOn key (events : Set Nat) := by
    intro first left last right equal
    rw [keyAt first left,keyAt last right] at equal
    exact source_completion_entry_key_injective p profile initial a b pre e w constraints
      inventory first last (entry first left) (entry last right) equal
  have subset : events.image key⊆stageCopyKeys stage (phase+1) := by
    intro value member
    obtain ⟨id,inside,rfl⟩:=Finset.mem_image.mp member
    rw [keyAt id inside]
    obtain ⟨index,before,position,positive⟩:=completed_prefix_event_position
      (w.graph e) w.mbarriers (stageObject stage) boundary id inside
    exact (entry id inside).before_boundary_key a b pre constraints admitted complete snapshot
      stage phase boundary previous bound previousActive previousPhase index position before
  have weight : ∀ id∈events,roleTransferBytes (key id).2=barrierCompletionBytes (w.graph e) id := by
    intro id member
    rw [keyAt id member]
    exact (entry id member).bytes.symm
  have budget : (∑ value∈events.image key,roleTransferBytes value.2)=2304*(phase+1) := by
    rw [Finset.sum_image injective]
    calc
      (∑ id∈events,roleTransferBytes (key id).2)=
          ∑ id∈events,barrierCompletionBytes (w.graph e) id :=
        Finset.sum_congr rfl weight
      _=barrierHistoryCompletionBytes (w.graph e) w.mbarriers (stageObject stage) boundary :=
        completed_prefix_byte_sum (w.graph e) w.mbarriers constraints.mbarriers
          (stageObject stage) boundary bound
      _=2304*(phase+1) := graph_completed_boundary_budget p profile initial a b pre e w
        constraints complete (stageObject stage) phase boundary bound state active number pending transactions
  have saturated:=source_copy_budget_saturation (events.image key) (stageCopyKeys stage (phase+1))
    subset (budget.trans (stage_copy_budget stage (phase+1)).symm)
  intro value member
  rw [←saturated] at member
  obtain ⟨id,inside,equal⟩:=Finset.mem_image.mp member
  exact ⟨id,entry id inside,inside,(keyAt id inside).symm.trans equal⟩

#print axioms source_completed_budget_covers_keys
end HopperMatmulParam
