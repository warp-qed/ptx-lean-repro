import Tests.Execution.LoadBuffering.CausalityProof

namespace PTX.Model.Tests.LoadBufferingExecution
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem ownership : graph.eventOwnership := by
  intro id event he
  have hm:=event_shape id event he
  simp only [events,List.mem_append,threadEvents,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_map] at hm
  rcases hm with (((rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl)) | rfl) | ⟨i,_,rfl⟩
  all_goals simp [Event.ownershipOK,Event.memory?,store,load,observerEvent,
    EventOrigin.participant]

theorem program_points : graph.uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  rw [actual_events]
  change ([⟨thread 0,0,0,0⟩,⟨thread 0,5,0,0⟩,⟨thread 0,7,0,0⟩,⟨thread 0,8,0,0⟩,
    ⟨thread 1,0,0,0⟩,⟨thread 1,5,0,0⟩,⟨thread 1,7,0,0⟩,⟨thread 1,8,0,0⟩] : List ProgramPoint).Nodup
  decide

theorem sc_structure : graph.SCStructure := by
  have noSC : ∀ id,¬graph.isSC id := by
    rintro id ⟨event,he,scope,hkind⟩
    have hp:=plain id event he
    simp [PlainEvent,hkind] at hp
  refine ⟨?_,?_,?_⟩
  · have empty : ∀ x y,¬Rel.TC (fun _ _ : Nat=>False) x y := by
      intro x y h
      induction h with
      | edge h=>cases h
      | tail _ h _=>cases h
    exact fun id h=>empty id id h
  · intro x y h;cases h
  · intro x y _ hx _ _
    exact False.elim (noSC x hx)

theorem candidate_constraints : CandidateConstraints observed witness := by
  refine
    { hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead graph plain)
      faultFree:=ExecutionCandidate.complete_faultFree _ complete
      ownership:=ownership
      programPoints:=program_points
      asyncIdentities:=ExecutionGraph.PlainEvents.async_identities graph plain
      asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique graph plain
      readsFromEndpoints:=rf_endpoints
      coherenceEndpoints:=co_endpoints
      scStructure:=sc_structure
      proxyFenceForms:=?_
      fullBarrierArrivals:=?_
      fullBarrierReturns:=?_
      barriers:=ExecutionGraph.PlainEvents.barriers graph plain geometry witness.barriers
      mbarriers:=ExecutionGraph.PlainEvents.mbarriers graph plain
      mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization (witness.base observed)
      bulkCompletion:=ExecutionGraph.PlainEvents.bulk_completion graph plain
      copyMBarrierCompletion:=ExecutionGraph.PlainEvents.copy_mbarrier_completion graph plain
      shuffles:=ExecutionGraph.PlainEvents.shuffles graph plain geometry witness.shuffles
      mma:=ExecutionGraph.PlainEvents.mma graph plain geometry witness.mma
      ldMatrix:=ExecutionGraph.PlainEvents.ldMatrix graph plain geometry witness.ldMatrix
      wgmma:=ExecutionGraph.PlainEvents.wgmma graph plain execution
        witness.wgmma witness.wgmmaControls (witness.cause observed)
      memory:=fun _=>enabled_memory_laws }
  · intro id point fence h
    change graph.proxyFence? id=some (point,fence) at h
    rw [ExecutionGraph.PlainEvents.no_proxyFence graph plain] at h
    cases h
  · intro id point use h
    change graph.barrierArrival? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierArrival graph plain] at h
    cases h
  · intro id point use h
    change graph.barrierReturn? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierReturn graph plain] at h
    cases h

/-- One actual candidate satisfies admission, every common component,
normal termination, no mixed-size race, and both dependent reads returning one. -/
theorem complete_consistent_load_buffering_allowed :
    Consistent observed ∧ observed.execution.Complete ∧
      graph.toByteGraph.noMixedSizeRace graph.po (witness.cause observed) ∧
      ∀ t : Fin 2,(observed.execution.finalState (coord t)).registers 3=
        some (.bits 32 1) :=
  ⟨⟨admission,⟨witness,candidate_constraints⟩⟩,complete,no_mixed_size_race,both_reads_one⟩

/-- This is the cycle deliberately not excluded by an NTA axiom in the
paper model. Both RF edges use actual stores, not initialization or taint. -/
theorem po_rf_has_cycle :
    ¬Rel.Acyclic (Rel.union graph.po
      (fun x y=>∃ byte,graph.rf byte (.event x) y)) := by
  intro acyclic
  have edge23 : Rel.union graph.po (fun x y=>∃ byte,graph.rf byte (.event x) y) 2 3 := by
    apply Or.inl
    simp [ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
      actual_events,events,threadEvents,Event.programPoint,EventOrigin.programPoint,
      ProgramPoint.before]
  have edge36 : Rel.union graph.po (fun x y=>∃ byte,graph.rf byte (.event x) y) 3 6 := by
    refine Or.inr ⟨⟨0,0⟩,?_⟩
    change rf ⟨0,0⟩ (.event 3) 6
    simp [rf,programRead,writer]
  have edge67 : Rel.union graph.po (fun x y=>∃ byte,graph.rf byte (.event x) y) 6 7 := by
    apply Or.inl
    simp [ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
      actual_events,events,threadEvents,Event.programPoint,EventOrigin.programPoint,
      ProgramPoint.before]
  have edge72 : Rel.union graph.po (fun x y=>∃ byte,graph.rf byte (.event x) y) 7 2 := by
    refine Or.inr ⟨⟨0,4⟩,?_⟩
    change rf ⟨0,4⟩ (.event 7) 2
    simp [rf,programRead,writer]
  exact acyclic 2 (Rel.TC.tail (Rel.TC.tail (Rel.TC.tail (Rel.TC.edge edge23) edge36) edge67) edge72)

#print axioms complete_consistent_load_buffering_allowed
#print axioms po_rf_has_cycle
end PTX.Model.Tests.LoadBufferingExecution
