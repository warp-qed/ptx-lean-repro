import Tests.Execution.StoreBuffering.MemoryProof
import Tests.Execution.StoreBuffering.OrderingProof

namespace PTX.Model.Tests.StoreBufferingExecution
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem cause_forward (byte : PhysicalByte) (x y : Nat)
    (h : witness.cause observed byte x y) : x<y :=
  ExecutionGraph.PlainEvents.cause_forward graph plain no_release (fun _ _ h=>h)
    po_forward completion_forward rf_forward witness.barriers witness.mbarriers byte x y h

theorem causal_coherence : graph.toByteGraph.CoherenceAxiom (witness.cause observed) := by
  intro x y byte vx vy hx hy hc
  have equal:=(single_writer x y byte vx vy hx hy).1
  have lt:=cause_forward byte x y hc
  omega

theorem causality_read_before_write :
    graph.toByteGraph.CausalityReadBeforeWrite (witness.cause observed) := by
  intro read write byte _ _ hc hrf
  have first:=cause_forward byte read write hc
  have second:=rf_forward byte write read hrf
  omega

theorem observation_targets_observer (x y : Nat)
    (h : graph.toByteGraph.Observation graph.po x y) : 10≤y := by
  induction h with
  | direct _ hr =>
    obtain ⟨byte,_,_,⟨bad,_⟩ | ⟨_,he⟩⟩:=hr
    · cases bad
    · omega
  | throughRMW _ _ _ _ last=>exact last

theorem proxy_bounded (byte : PhysicalByte) (x y : Nat)
    (h : graph.proxyPreservedBaseFor (witness.base observed) byte x y) : orderBound x y :=
  ExecutionGraph.PlainEvents.proxy_base_into graph plain (witness.base observed) orderBound
    orderBound_transitive base_bounded (fun {_ _} h=>completion_bound _ _ h) byte x y h

theorem causality_write_before_read :
    graph.toByteGraph.CausalityWriteBeforeRead (witness.cause observed) := by
  rintro write read byte source value hw hr hc ⟨ha,hb,rfl,_⟩ hrf
  rcases hrf with ⟨_,_,⟨_,program⟩ | ⟨bad,_⟩⟩
  · have write_eq:=((writes_canonical write byte value).mp hw).2.1
    have noBarrier:=ExecutionGraph.PlainEvents.no_mbarrier graph plain
    have noWait:=ExecutionGraph.PlainEvents.no_asyncWait graph plain
    have reduced:=(graph.wgmmaAwareCause_iff_without_completions
      witness.barriers witness.mbarriers noBarrier noWait byte write read).mp hc
    rcases reduced with hp | ⟨middle,ho,hp⟩
    · have bound:=proxy_bounded byte write read hp
      rw [write_eq] at bound
      rcases program with ⟨rfl,range⟩ | ⟨rfl,range⟩
      · simp [writer,show ¬byte.offset<4 from by omega,orderBound] at bound
      · simp [writer,range,orderBound] at bound
    · have middle_bound:=observation_targets_observer write middle ho
      have bound:=(proxy_bounded byte middle read hp).1
      rcases program with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  · cases bad

theorem program_memory_index (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : graph.memory? id=some op) (bound : id<9) :
    id=2 ∨ id=3 ∨ id=6 ∨ id=7 := by
  by_contra absent
  have h2 : id≠2:=by tauto
  have h3 : id≠3:=by tauto
  have h6 : id≠6:=by tauto
  have h7 : id≠7:=by tauto
  rw [operation_lookup] at hm
  have hn : ¬(10 ≤ id ∧ id < 18):=by omega
  simp [operation,h2,h3,h6,h7,hn] at hm

theorem po_not_strong (x y : Nat) (ordered : graph.po x y) :
    ¬graph.toByteGraph.strong graph.po x y := by
  rintro ⟨a,b,ha,hb,hs⟩
  have bound:=po_bound x y ordered
  obtain ⟨p,q,hp,hq,_⟩:=ordered
  have hxBound:=point_bound x p hp
  have hyBound:=point_bound y q hq
  have hx:=program_memory_index x a ha (by omega)
  have hy:=program_memory_index y b hb (by omega)
  change graph.memory? x=some a at ha
  change graph.memory? y=some b at hb
  rcases hx with rfl | rfl | rfl | rfl
  all_goals rcases hy with rfl | rfl | rfl | rfl
  all_goals simp [orderBound] at bound
  all_goals rw [operation_lookup] at ha hb
  all_goals simp only [operation,ite_true,ite_false,reduceCtorEq] at ha hb
  all_goals cases ha;cases hb
  all_goals simp [MemoryOperation.morallyStrong,store,load,access,
    Footprint.completelyOverlap] at hs

def communicationRank (id : Nat) : Nat :=
  if id=2 ∨ id=6 then 1 else if 10 ≤ id then 2 else 0

theorem communication_increases (x y : Nat) (h : graph.toByteGraph.communication x y) :
    communicationRank x<communicationRank y := by
  obtain ⟨byte,hr | hc | ⟨_,hf⟩⟩:=h
  · rcases hr with ⟨_,_,⟨bad,_⟩ | ⟨eq,rfl⟩⟩
    · cases bad
    · have he:=WriteSource.event.inj eq
      rw [he]
      unfold writer
      have h2 : 10+byte.offset≠2:=by omega
      have h6 : 10+byte.offset≠6:=by omega
      split <;> simp [communicationRank,h2,h6]
  · rcases hc with ⟨_,_,bad,_⟩
    cases bad
  · obtain ⟨source,hr,hc⟩:=hf
    rcases hc with ⟨_,_,rfl,eq⟩
    rcases hr with ⟨_,_,⟨_,program⟩ | ⟨bad,_⟩⟩
    · have he:=WriteSource.event.inj eq
      rw [he]
      rcases program with ⟨rfl,range⟩ | ⟨rfl,range⟩
      · simp [communicationRank,writer,show ¬byte.offset<4 from by omega]
      · simp [communicationRank,writer,range]
    · cases bad

theorem sc_per_location : graph.toByteGraph.SCPerLocation graph.po := by
  intro slice pairwise id path
  have increasing : Rel.Subset
      (Rel.restrict (Rel.union graph.po
        (Rel.inter (graph.toByteGraph.strong graph.po) graph.toByteGraph.communication)) slice)
      (fun x y=>communicationRank x<communicationRank y) := by
    intro x y edge
    obtain ⟨hx,hpo | ⟨_,hc⟩,hy⟩:=edge
    · have distinct : x≠y := by intro eq;subst y;exact graph.po_irreflexive x hpo
      exact False.elim (po_not_strong x y hpo (pairwise x y hx hy distinct))
    · exact communication_increases x y hc
  have same : communicationRank id<communicationRank id :=
    Rel.tc_of_transitive (r:=fun x y=>communicationRank x<communicationRank y)
      (fun {_ _ _} h k=>Nat.lt_trans h k) (Rel.tc_mono increasing path)
  exact Nat.lt_irrefl _ same

theorem enabled_memory_laws :
    graph.toByteGraph.EnabledMemoryLaws graph.po (witness.cause observed) :=
  ⟨read_sources,value_agreement,coherence_structure,coherence_comparability,coherence_races,
    causal_coherence,single_copy,rmw_atomicity,sc_per_location,
    causality_read_before_write,causality_write_before_read⟩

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
  change ([⟨thread 0,0,0,0⟩,⟨thread 0,4,0,0⟩,⟨thread 0,7,0,0⟩,⟨thread 0,8,0,0⟩,
    ⟨thread 1,0,0,0⟩,⟨thread 1,4,0,0⟩,⟨thread 1,7,0,0⟩,⟨thread 1,8,0,0⟩] : List ProgramPoint).Nodup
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
normal termination, no mixed-size race, and both stale read results. -/
theorem complete_consistent_store_buffering_allowed :
    Consistent observed ∧ observed.execution.Complete ∧
      graph.toByteGraph.noMixedSizeRace graph.po (witness.cause observed) ∧
      ∀ t : Fin 2,(observed.execution.finalState (coord t)).registers 3=
        some (.bits 32 0) :=
  ⟨⟨admission,⟨witness,candidate_constraints⟩⟩,complete,no_mixed_size_race,both_reads_zero⟩

/-- The allowed complete execution has the SB cycle when program order is
combined with communication across all locations. The common model therefore
must retain SC-per-location instead of imposing global SC. -/
theorem all_location_order_has_cycle :
    ¬Rel.Acyclic (Rel.union graph.po graph.toByteGraph.communication) := by
  intro acyclic
  have edge23 : Rel.union graph.po graph.toByteGraph.communication 2 3 := by
    apply Or.inl
    simp [ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
      actual_events,events,threadEvents,Event.programPoint,EventOrigin.programPoint,
      ProgramPoint.before]
  have edge36 : Rel.union graph.po graph.toByteGraph.communication 3 6 := by
    refine Or.inr ⟨⟨0,4⟩,Or.inr (Or.inr ⟨by decide,.initial,?_,?_⟩)⟩
    · exact ⟨rfl,by decide,Or.inl ⟨rfl,Or.inl ⟨rfl,by decide⟩⟩⟩
    · exact ⟨rfl,by decide,rfl,rfl⟩
  have edge67 : Rel.union graph.po graph.toByteGraph.communication 6 7 := by
    apply Or.inl
    simp [ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
      actual_events,events,threadEvents,Event.programPoint,EventOrigin.programPoint,
      ProgramPoint.before]
  have edge72 : Rel.union graph.po graph.toByteGraph.communication 7 2 := by
    refine Or.inr ⟨⟨0,0⟩,Or.inr (Or.inr ⟨by decide,.initial,?_,?_⟩)⟩
    · exact ⟨rfl,by decide,Or.inl ⟨rfl,Or.inr ⟨rfl,by decide⟩⟩⟩
    · exact ⟨rfl,by decide,rfl,rfl⟩
  exact acyclic 2 (Rel.TC.tail (Rel.TC.tail (Rel.TC.tail (Rel.TC.edge edge23) edge36) edge67) edge72)

#print axioms complete_consistent_store_buffering_allowed

end PTX.Model.Tests.StoreBufferingExecution
