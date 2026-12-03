import Kernels.MoEExperts.AddressArithmeticProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem history_events_read_only (p : Params) (thread : ThreadCoord (geometry p)) (clock : Nat)
    (history : List IterationData) (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈historyEvents p thread clock history) :
    event.memory?.bind MemoryOperation.write≠some access:=by
  induction history with
  | nil=>simp [historyEvents] at member
  | cons data earlier ih=>
    simp only [historyEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with old|rfl|rfl
    · exact ih old
    · simp [inputEvent,Event.memory?]
    · simp [inputEvent,Event.memory?]

theorem thread_event_write_cases (p : Params) (thread : ThreadCoord (geometry p))
    (d : ThreadData) (O : Oracle) (valid : d.valid p thread O)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈d.events p thread)
    (written : event.memory?.bind MemoryOperation.write=some access) :
    ∃ (acc : ℝ) (clock : Nat),
      rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=false ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
        ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok access ∧ event=outputEvent p thread clock access:=by
  simp only [ThreadData.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((hstart|hparameter)|hbody)|hexit
  · subst event;simp [Event.memory?] at written
  · obtain ⟨slot,_,same⟩:=List.mem_map.mp hparameter
    subst event
    simp [parameterEvent,Event.memory?] at written
  · have facts:=valid.2
    cases kind : d.outcome with
    | rowInactive=>simp [kind] at hbody
    | colInactive=>simp [kind] at hbody
    | unselected value route write=>
      rw [kind] at facts
      simp only [kind,List.mem_cons,List.not_mem_nil,or_false] at hbody
      rcases hbody with rfl|rfl
      · simp [routeEvent,Event.memory?] at written
      · change some write=some access at written
        have same : write=access:=Option.some.inj written
        subst access
        exact ⟨0,37,facts.1,facts.2.1,facts.2.2.2.2,rfl⟩
    | selected value route history write=>
      rw [kind] at facts
      simp only [kind,List.mem_append,List.mem_singleton] at hbody
      rcases hbody with (rfl|hhistory)|rfl
      · simp [routeEvent,Event.memory?] at written
      · exact False.elim (history_events_read_only p thread 39 history event access hhistory written)
      · change some write=some access at written
        have same : write=access:=Option.some.inj written
        subst access
        exact ⟨historyAccumulator history,46+9*history.length,
          facts.1,facts.2.1,facts.2.2.2.2.2.2,rfl⟩
  · subst event;simp [exitEvent,Event.memory?] at written

theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (acc : ℝ) (clock : Nat) (access : MemoryAccess SymbolicByte),
      rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=false ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread clock access) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
        ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok access ∧
      access.atPhysical (memory p).layout byte value:=by
  obtain ⟨op,hm,access,hw,physical⟩:=written
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at physical
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at hm
  | some event=>
    have operation : event.memory?=some op:=by simpa [ExecutionGraph.memory?,he] using hm
    have writesHere : event.memory?.bind MemoryOperation.write=some access:=by rw [operation];exact hw
    have member : event∈e.events:=List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
    rcases member with ((hstart|hraw)|hend)|hobserver
    · subst event;simp [Event.memory?] at writesHere
    · obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hraw
      obtain ⟨d,valid,answers,final⟩:=consistent_thread_data p profile initial routes inputs weights
        pre e consistent complete thread
      change event∈(runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events at ht
      rw [final,final_events p thread d (e.execution.oracle thread) valid] at ht
      obtain ⟨acc,clock,hr,hc,actual,same⟩:=thread_event_write_cases p thread d
        (e.execution.oracle thread) valid event access ht writesHere
      exact ⟨thread,acc,clock,access,hr,hc,by simpa only [same] using he,actual,physical⟩
    · subst event;simp [Event.memory?] at writesHere
    · obtain ⟨site,hs,same⟩:=List.mem_map.mp hobserver
      subst event
      simp [observerEvent,Event.memory?] at writesHere

#print axioms history_events_read_only
#print axioms thread_event_write_cases
#print axioms complete_write_global_access
end MoEExperts
