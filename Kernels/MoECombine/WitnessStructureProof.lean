import Kernels.MoECombine.WitnessObservationProof
import Common.Proof.Witness.IndependentWriterWitnessRules
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def sameThreadIncreasing (x y : Event SymbolicByte) : Prop :=
  ∀ first last,x.programPoint=some first → y.programPoint=some last →
    first.thread=last.thread → first.instruction<last.instruction

theorem data_events_program_owner (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (he : event ∈ d.events p thread)
    (point : ProgramPoint) (hp : event.programPoint=some point) :
    point.thread=(geometry p).threadId thread ∧ point.slot=0 ∧ point.phase=0 := by
  simp only [ThreadData.events,List.mem_append,List.mem_singleton] at he
  rcases he with ((hstart | hpar)|hactive)|hexit
  · subst event;cases hp;exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hpar
    cases hp;exact ⟨rfl,rfl,rfl⟩
  · cases ho : d.outcome with
    | rowInactive=>simp [ho] at hactive
    | colInactive=>simp [ho] at hactive
    | active left right read0 read1 write=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hactive
      rcases hactive with rfl | rfl | rfl <;> cases hp <;> exact ⟨rfl,rfl,rfl⟩
  · subst event;cases hp;exact ⟨rfl,rfl,rfl⟩

theorem data_events_increasing (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData) :
    (d.events p thread).Pairwise sameThreadIncreasing := by
  cases ho : d.outcome <;>
    simp [ThreadData.events,ThreadData.exitInstruction,ho,List.finRange,sameThreadIncreasing,
      parameterEvent,inputEvent,outputEvent,exitEvent,Event.programPoint,EventOrigin.programPoint]
#print axioms data_events_program_owner
#print axioms data_events_increasing


theorem witness_raw_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1) :
    (witnessExecution p profile initial score0 score1).events.Pairwise sameThreadIncreasing := by
  change ((geometry p).threadCoords.flatMap
    (witnessExecution p profile initial score0 score1).threadEvents).Pairwise sameThreadIncreasing
  apply List.pairwise_flatMap.mpr
  constructor
  · intro thread ht
    rw [witness_thread_events p profile initial score0 score1 pre thread]
    exact data_events_increasing p thread _
  · apply List.Pairwise.imp _ (geometry p).threadCoords_nodup
    intro first last hne x hx y hy a b hxa hyb heq
    rw [witness_thread_events p profile initial score0 score1 pre first] at hx
    rw [witness_thread_events p profile initial score0 score1 pre last] at hy
    have hfirst:=(data_events_program_owner p first _ x hx a hxa).1
    have hlast:=(data_events_program_owner p last _ y hy b hyb).1
    exact False.elim (hne ((geometry p).threadId_injective (hfirst.symm.trans (heq.trans hlast))))

theorem witness_events_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1) :
    (witnessObserved p profile initial score0 score1 pre).events.Pairwise sameThreadIncreasing := by
  let e:=witnessObserved p profile initial score0 score1 pre
  have hobs : e.observerEvents.Pairwise sameThreadIncreasing := by
    unfold ObservedExecution.observerEvents
    rw [List.pairwise_map]
    apply List.pairwise_of_forall
    intro a b first last hfirst hlast heq
    cases hfirst
  have hobsnone (event : Event SymbolicByte) (he : event ∈ e.observerEvents) : event.programPoint=none := by
    obtain ⟨site,hs,rfl⟩:=List.mem_map.mp he
    rfl
  change e.events.Pairwise sameThreadIncreasing
  unfold ObservedExecution.events
  apply List.pairwise_append.mpr
  refine ⟨?_,hobs,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨?_,by simp,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨by simp,witness_raw_increasing p profile initial score0 score1 pre,?_⟩
      intro x hx y hy a b hxa hyb heq
      have hxeq:=List.mem_singleton.mp hx
      subst x
      cases hxa
    · intro x hx y hy a b hxa hyb heq
      have hyeq:=List.mem_singleton.mp hy
      subst y
      cases hyb
  · intro x hx y hy a b hxa hyb heq
    rw [hobsnone y hy] at hyb
    cases hyb
#print axioms witness_raw_increasing
#print axioms witness_events_increasing


theorem witness_program_points_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp _ (witness_events_increasing p profile initial score0 score1 pre)
  intro x y hxy first hfirst last hlast heq
  subst last
  have hbad:=hxy first first hfirst hlast rfl
  omega

theorem witness_po_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).po x y) :
    x<y := by
  let g:=(witnessObserved p profile initial score0 score1 pre).toGraph rf co sc
  obtain ⟨first,last,hfirst,hlast,hbefore⟩:=h
  change g.programPoint x=some first at hfirst
  change g.programPoint y=some last at hlast
  have hne : x≠y := by
    intro heq;subst y
    exact first.before_irreflexive (by
      have hp : first=last:=Option.some.inj (hfirst.symm.trans hlast)
      simpa only [hp] using hbefore)
  by_contra hnot
  have hrev : y<x:=by omega
  cases hx : g.event? x with
  | none=>simp [ExecutionGraph.programPoint,hx] at hfirst
  | some ex=>
    cases hy : g.event? y with
    | none=>simp [ExecutionGraph.programPoint,hy] at hlast
    | some ey=>
      simp only [ExecutionGraph.programPoint,hx,Option.bind_some] at hfirst
      simp only [ExecutionGraph.programPoint,hy,Option.bind_some] at hlast
      obtain ⟨hxb,hxval⟩:=List.getElem?_eq_some_iff.mp hx
      obtain ⟨hyb,hyval⟩:=List.getElem?_eq_some_iff.mp hy
      have hpair:=(witness_events_increasing p profile initial score0 score1 pre).rel_getElem_of_lt hyb hxb hrev
      rw [hyval,hxval] at hpair
      have hbad:=hpair last first hlast hfirst hbefore.1.symm
      have hb:=hbefore.2
      omega
#print axioms witness_program_points_unique
#print axioms witness_po_forward


theorem data_events_basic (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (he : event ∈ d.events p thread) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  simp only [ThreadData.events,List.mem_append,List.mem_singleton] at he
  rcases he with ((hstart | hpar)|hactive)|hexit
  · subst event
    simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hpar
    simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,parameterEvent,EventOrigin.participant]
  · cases ho : d.outcome with
    | rowInactive=>simp [ho] at hactive
    | colInactive=>simp [ho] at hactive
    | active left right read0 read1 write=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hactive
      rcases hactive with rfl | rfl | rfl <;>
        simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,inputEvent,outputEvent,
          inputOperation,outputOperation,EventOrigin.participant]
  · subst event
    simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,exitEvent]

theorem witness_event_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).event? id=some event) :
    event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩ ∨
    (∃ thread,event ∈ (witnessData p initial score0 score1 pre thread).events p thread) ∨
    event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ ∨
    (∃ site ∈ observationSites p,event=
      observerEvent (geometry p).launch site (resultMemory p initial score0 score1 site.physical)) := by
  have hm : event ∈ (witnessObserved p profile initial score0 score1 pre).events:=List.mem_of_getElem? he
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hm
  rcases hm with ((hstart | hraw)|hend)|hobs
  · exact Or.inl hstart
  · obtain ⟨thread,ht⟩:=((witnessObserved p profile initial score0 score1 pre).execution.event_mem event).mp hraw
    change event ∈ (witnessExecution p profile initial score0 score1).threadEvents thread at ht
    rw [witness_thread_events p profile initial score0 score1 pre thread] at ht
    exact Or.inr (Or.inl ⟨thread,ht⟩)
  · exact Or.inr (Or.inr (Or.inl hend))
  · obtain ⟨site,hs,rfl⟩:=List.mem_map.mp hobs
    exact Or.inr (Or.inr (Or.inr ⟨site,hs,rfl⟩))

theorem witness_event_basic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).event? id=some event) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  rcases witness_event_partition p profile initial score0 score1 pre rf co sc id event he with
    rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · exact data_events_basic p thread _ event ht
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,observerEvent,EventOrigin.participant]
#print axioms witness_event_basic


end MoECombine
