import Tests.Execution.TensorMapHistory.ArbitraryControlMatchingProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem complete_filterMap_nodup {α : Type} (ids : List Nat) (get : Nat → Option α)
    (distinct : ids.Nodup) (lookups : ∀ id∈ids,∃ event,get id=some event)
    (collision : ∀ first∈ids,∀ last∈ids,∀ event,get first=some event → get last=some event → first=last) :
    (ids.filterMap get).Nodup ∧ (ids.filterMap get).length=ids.length := by
  revert distinct lookups collision
  induction ids with
  | nil=>simp
  | cons head tail ih=>
    intro distinct lookups collision
    obtain ⟨headAbsent,tailDistinct⟩:=List.nodup_cons.mp distinct
    have rest:=ih tailDistinct
      (fun id member=>lookups id (List.mem_cons_of_mem _ member))
      (fun first firstHere last lastHere event left right=>
        collision first (List.mem_cons_of_mem _ firstHere) last (List.mem_cons_of_mem _ lastHere) event left right)
    obtain ⟨event,found⟩:=lookups head (by simp)
    have projected : (head::tail).filterMap get=event::tail.filterMap get := by simp [List.filterMap_cons,found]
    rw [projected]
    refine ⟨List.nodup_cons.mpr ⟨?_,rest.1⟩,by simp [rest.2]⟩
    intro repeated
    obtain ⟨other,member,lookup⟩:=List.mem_filterMap.mp repeated
    have equal:=collision head (by simp) other (List.mem_cons_of_mem _ member) event found lookup
    exact headAbsent (by rw [equal];exact member)

/-- A projection of the ORIGINAL object's matching order,not a second
serialization or admissibility rule. Each ID resolves to its actual event. -/
noncomputable def matchedControlEvents (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (object : PhysicalByte) : List (Event SymbolicByte) :=
  (matching.history object).filterMap graph.event?

/-- The real matching contains each actual control exactly once,on the one
real shared object. It is a PERMUTATION of the source projection:the asynchronous
completion is not forced into enumeration order or given a16B count. -/
theorem accepted_control_serialization_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    ∃ map rounds,map.valid ∧
      mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds ∧
      (matchedControlEvents (witness.graph (.stream trace memoryPlan)) witness.mbarriers ⟨6,128⟩).Perm
        (consumerControlSourceEvents map rounds) ∧
      (witness.mbarriers.history ⟨6,128⟩).length=rounds+5 ∧
      ∀ object,object≠⟨6,128⟩ → witness.mbarriers.history object=[] := by
  obtain ⟨map,rounds,valid,projected,source⟩:=accepted_control_history_source profile trace complete witness constraints
  have lookupAll : ∀ id∈witness.mbarriers.history ⟨6,128⟩,
      ∃ event,(witness.graph (.stream trace memoryPlan)).event? id=some event := by
    intro id member
    obtain ⟨index,position⟩:=List.mem_iff_getElem?.mp member
    obtain ⟨_,event,record,lookup,_⟩:=source ⟨6,128⟩ index id position
    exact ⟨event,lookup⟩
  have noCollision : ∀ first∈witness.mbarriers.history ⟨6,128⟩,
      ∀ last∈witness.mbarriers.history ⟨6,128⟩,∀ event,
      (witness.graph (.stream trace memoryPlan)).event? first=some event →
      (witness.graph (.stream trace memoryPlan)).event? last=some event → first=last := by
    intro first firstHere last lastHere event left right
    obtain ⟨index,position⟩:=List.mem_iff_getElem?.mp firstHere
    obtain ⟨_,actual,record,lookup,kind,_⟩:=source ⟨6,128⟩ index first position
    have same:=Option.some.inj (lookup.symm.trans left)
    subst actual
    exact complete_trace_control_event_unique profile trace complete witness first last event record left right kind
  have mapped:=complete_filterMap_nodup (witness.mbarriers.history ⟨6,128⟩)
    (witness.graph (.stream trace memoryPlan)).event?
    (constraints.mbarriers.uniqueHistory ⟨6,128⟩) lookupAll noCollision
  have members : ∀ event,event∈matchedControlEvents (witness.graph (.stream trace memoryPlan)) witness.mbarriers ⟨6,128⟩ ↔
      event∈consumerControlSourceEvents map rounds := by
    intro event
    constructor
    · intro member
      obtain ⟨id,here,lookup⟩:=List.mem_filterMap.mp member
      obtain ⟨index,position⟩:=List.mem_iff_getElem?.mp here
      obtain ⟨_,actual,record,found,kind,present,_⟩:=source ⟨6,128⟩ index id position
      have equal:=Option.some.inj (found.symm.trans lookup)
      subst actual
      exact present
    · intro member
      have actual : event∈mbarrierEvents (witness.graph (.stream trace memoryPlan)).events := by rw [projected];exact member
      obtain ⟨inGraph,record,kind⟩:=(mem_mbarrierEvents _ event).mp actual
      obtain ⟨id,lookup⟩:=List.mem_iff_getElem?.mp inGraph
      have actualLookup : (witness.graph (.stream trace memoryPlan)).event? id=some event:=lookup
      have found : (witness.graph (.stream trace memoryPlan)).mbarrier? id=some record := by
        simp only [ExecutionGraph.mbarrier?,actualLookup,kind]
      obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers id record found
      have address:=consumer_control_source_address map rounds event record member kind
      rw [address] at layout
      have equal:=arbitrary_barrier_object profile trace witness id object layout
      subst object
      exact List.mem_filterMap.mpr ⟨id,List.mem_of_getElem? position,lookup⟩
  have permutation:= (List.perm_ext_iff_of_nodup mapped.1 (consumer_control_source_nodup map rounds)).mpr members
  refine ⟨map,rounds,valid,projected,permutation,?_,?_⟩
  · calc
      (witness.mbarriers.history ⟨6,128⟩).length=(matchedControlEvents (witness.graph (.stream trace memoryPlan)) witness.mbarriers ⟨6,128⟩).length:=mapped.2.symm
      _=(consumerControlSourceEvents map rounds).length:=permutation.length_eq
      _=rounds+5:=consumer_control_source_length map rounds
  · intro object foreign
    cases history : witness.mbarriers.history object with
    | nil=>rfl
    | cons id remaining=>
      have position : ExecutionGraph.mbarrierPosition witness.mbarriers object 0 id := by
        simp only [ExecutionGraph.mbarrierPosition,history,List.getElem?_cons_zero]
      exact False.elim (foreign (source object 0 id position).1)

#print axioms accepted_control_serialization_source
/-- Same original Consistent witness,complete actual inventory and protocol
serialization. Completion placement/count and phase choices remain determined
by the original lifecycle rules,not by this representation theorem. -/
theorem consistent_control_serialization_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace memoryPlan)) :
    ∃ witness,CandidateConstraints (.stream trace memoryPlan) witness ∧
      ∃ map rounds,map.valid ∧
        mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds ∧
        (matchedControlEvents (witness.graph (.stream trace memoryPlan)) witness.mbarriers ⟨6,128⟩).Perm
          (consumerControlSourceEvents map rounds) ∧
        (witness.mbarriers.history ⟨6,128⟩).length=rounds+5 ∧
        ∀ object,object≠⟨6,128⟩ → witness.mbarriers.history object=[] := by
  obtain ⟨witness,constraints⟩:=consistent.2
  exact ⟨witness,constraints,accepted_control_serialization_source profile trace complete witness constraints⟩

#print axioms consistent_control_serialization_source
end PTX.Model.Tests.TensorMapHistory
