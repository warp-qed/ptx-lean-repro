import Common.Proof.Execution.Trace.SourceIdentityRules
import Common.PTX.MemoryModel.Relations.RelationWellFormed
import Mathlib.Data.List.Nodup
namespace PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Logical identity projection only; enumeration creates no causality edge. -/
def Event.asyncOrigin? (event : Event SymbolicByte) : Option EventOrigin:=
  match event.origin with
  | .asynchronous issuer instruction agent slot=>some (.asynchronous issuer instruction agent slot)
  | _=>none

def asyncOrigins (events : List (Event SymbolicByte)) : List EventOrigin:=events.filterMap Event.asyncOrigin?

theorem asyncOrigins_append (first last : List (Event SymbolicByte)) :
    asyncOrigins (first++last)=asyncOrigins first++asyncOrigins last:=List.filterMap_append

theorem Event.asyncOrigin?_some (event : Event SymbolicByte) (origin : EventOrigin) :
    event.asyncOrigin?=some origin ↔ event.origin=origin ∧ origin.asyncIdentity?.isSome:=by
  rcases event with ⟨actual,kind⟩
  cases actual <;> cases origin <;> simp [Event.asyncOrigin?,EventOrigin.asyncIdentity?]

theorem asyncOrigins_eq_map (events : List (Event SymbolicByte))
    (allAsync : ∀ event∈events,event.origin.asyncIdentity?.isSome) :
    asyncOrigins events=events.map Event.origin:=by
  induction events with
  | nil=>rfl
  | cons event rest ih=>
    have here:=allAsync event (by simp)
    have tail:=ih (by intro other member;exact allAsync other (by simp [member]))
    have projection:=Event.asyncOrigin?_some event event.origin
    simp only [asyncOrigins,List.filterMap_cons,List.map_cons]
    rw [projection.mpr ⟨rfl,here⟩]
    exact congrArg (List.cons event.origin) tail

abbrev StateSourceSlotIdentity (thread : ThreadId) (state : MachineState) : Prop:=
  StateSourceIdentity thread state ∧ (asyncOrigins state.events).Nodup

theorem state_source_slot_identity_of_events_equal (thread : ThreadId) (first last : MachineState)
    (events : last.events=first.events) (clock : first.instruction≤last.instruction)
    (property : StateSourceSlotIdentity thread first) : StateSourceSlotIdentity thread last:=
  ⟨state_source_identity_of_events_equal thread first last events clock property.1,
    by simpa only [events] using property.2⟩

theorem state_source_async_origin_before (thread : ThreadId) (state : MachineState)
    (property : StateSourceIdentity thread state) (origin : EventOrigin) (member : origin∈asyncOrigins state.events) :
    ∃ issuer instruction agent slot,origin=.asynchronous issuer instruction agent slot ∧ instruction<state.instruction:=by
  obtain ⟨event,here,projection⟩:=List.mem_filterMap.mp member
  obtain ⟨equal,asynchronous⟩:=(Event.asyncOrigin?_some event origin).mp projection
  cases origin with
  | program point=>cases asynchronous
  | observer launch address=>cases asynchronous
  | boundary launch=>cases asynchronous
  | asynchronous issuer instruction agent slot=>
    obtain ⟨point,record,issue,same⟩:=property.2.known event here ⟨issuer,instruction,agent⟩ (by rw [equal];rfl)
    have owner:=(property.2.owner point record issue).2
    have instructionEq:=congrArg AsyncIdentity.instruction same
    have before:=property.1.before point (List.mem_filterMap.mpr ⟨_,issue,rfl⟩)
    exact ⟨issuer,instruction,agent,slot,rfl,by change record.identity.instruction=instruction at instructionEq;omega⟩

theorem asyncOrigins_nodup_append_at_state (thread : ThreadId) (state : MachineState)
    (fresh : List (Event SymbolicByte)) (property : StateSourceSlotIdentity thread state)
    (newUnique : (asyncOrigins fresh).Nodup)
    (newClock : ∀ origin∈asyncOrigins fresh,∃ issuer agent slot,
      origin=.asynchronous issuer state.instruction agent slot) :
    (asyncOrigins (state.events++fresh)).Nodup:=by
  rw [asyncOrigins_append]
  apply List.nodup_append.mpr
  refine ⟨property.2,newUnique,?_⟩
  intro origin oldHere other newHere equal
  subst other
  obtain ⟨issuer,instruction,agent,slot,oldOrigin,before⟩:=
    state_source_async_origin_before thread state property.1 origin oldHere
  obtain ⟨actual,actualAgent,actualSlot,newOrigin⟩:=newClock origin newHere
  have same:=EventOrigin.asynchronous.inj (oldOrigin.symm.trans newOrigin)
  omega

namespace MachineState

theorem initial_source_slot_identity (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    StateSourceSlotIdentity (geometry.threadId thread) (initial geometry thread):=by
  refine ⟨initial_source_identity geometry thread,?_⟩
  simp [asyncOrigins,Event.asyncOrigin?,initial,List.filterMap_cons,List.filterMap_nil]

theorem emit_one_source_slot_identity (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (kind : EventKind SymbolicByte)
    (property : StateSourceSlotIdentity (geometry.threadId thread) s)
    (noReturn : ∀ use,kind≠.barrierReturn use) (noIssue : ∀ record,kind≠.asyncIssue record) :
    StateSourceSlotIdentity (geometry.threadId thread) ((s.emitKinds geometry thread [kind]).advance):=by
  refine ⟨emit_one_source_identity s geometry thread kind property.1 noReturn noIssue,?_⟩
  simpa [emitKinds,advance,asyncOrigins_append,asyncOrigins,Event.asyncOrigin?,List.filterMap_cons,List.filterMap_nil] using property.2

theorem emit_two_source_slot_identity (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (first second : EventKind SymbolicByte)
    (property : StateSourceSlotIdentity (geometry.threadId thread) s)
    (noFirstReturn : ∀ use,first≠.barrierReturn use)
    (noIssues : ∀ record,first≠.asyncIssue record ∧ second≠.asyncIssue record) :
    StateSourceSlotIdentity (geometry.threadId thread) ((s.emitKinds geometry thread [first,second]).advance):=by
  refine ⟨emit_two_source_identity s geometry thread first second property.1 noFirstReturn noIssues,?_⟩
  simpa [emitKinds,advance,asyncOrigins_append,asyncOrigins,Event.asyncOrigin?,List.filterMap_cons,List.filterMap_nil] using property.2
end MachineState
#print axioms Event.asyncOrigin?_some
#print axioms asyncOrigins_eq_map
#print axioms state_source_async_origin_before
#print axioms asyncOrigins_nodup_append_at_state
#print axioms MachineState.initial_source_slot_identity
#print axioms MachineState.emit_one_source_slot_identity
#print axioms MachineState.emit_two_source_slot_identity
end PTX.Model
