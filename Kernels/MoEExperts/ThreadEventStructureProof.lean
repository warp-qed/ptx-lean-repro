import Kernels.MoEExperts.WitnessObservationProof
import Common.Proof.Witness.IndependentWriterWitnessRules
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def sameThreadIncreasing (x y : Event SymbolicByte) : Prop :=
  ∀ first last,x.programPoint=some first → y.programPoint=some last →
    first.thread=last.thread → first.instruction<last.instruction

theorem history_event_range (p : Params) (thread : ThreadCoord (geometry p))
    (base : Nat) (history : List IterationData) (event : Event SymbolicByte)
    (hmem : event∈historyEvents p thread base history) :
    ∃ (point : Nat) (access : MemoryAccess SymbolicByte),
      event=inputEvent p thread point access ∧ base+2≤point ∧ point<base+9*history.length := by
  induction history with
  | nil=>simp [historyEvents] at hmem
  | cons data earlier ih=>
    simp only [historyEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with previous | rfl | rfl
    · obtain ⟨point,access,he,hl,hu⟩:=ih previous
      exact ⟨point,access,he,hl,by simp only [List.length_cons];omega⟩
    · exact ⟨base+9*earlier.length+2,data.readA,rfl,by omega,by simp only [List.length_cons];omega⟩
    · exact ⟨base+9*earlier.length+3,data.readB,rfl,by omega,by simp only [List.length_cons];omega⟩
theorem history_events_increasing (p : Params) (thread : ThreadCoord (geometry p))
    (base : Nat) (history : List IterationData) :
    (historyEvents p thread base history).Pairwise sameThreadIncreasing := by
  induction history with
  | nil=>simp [historyEvents]
  | cons data earlier ih=>
    apply List.pairwise_append.mpr
    refine ⟨ih,?_,?_⟩
    · simp [sameThreadIncreasing,inputEvent,Event.programPoint,EventOrigin.programPoint]
    · intro x hx y hy first last hfirst hlast heq
      obtain ⟨point,access,rfl,hl,hu⟩:=history_event_range p thread base earlier x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl <;> cases hfirst <;> cases hlast <;> dsimp only at ⊢ <;> omega

inductive EventCase (p : Params) (thread : ThreadCoord (geometry p)) : Event SymbolicByte → Prop where
  | start : EventCase p thread ⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩
  | parameter (slot : ParameterSlot) (answer : ParameterArgument slot) :
      EventCase p thread (parameterEvent p thread slot answer.encoded answer.size)
  | input (clock : Nat) (access : MemoryAccess SymbolicByte) : EventCase p thread (inputEvent p thread clock access)
  | output (clock : Nat) (access : MemoryAccess SymbolicByte) : EventCase p thread (outputEvent p thread clock access)
  | exited (clock : Nat) : EventCase p thread (exitEvent p thread clock)

theorem data_event_cases (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (member : event∈d.events p thread) : EventCase p thread event:=by
  simp only [ThreadData.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((rfl|hparam)|hbody)|rfl
  · exact .start
  · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp hparam
    exact .parameter slot (d.answers slot)
  · cases kind : d.outcome with
    | rowInactive=>simp [kind] at hbody
    | colInactive=>simp [kind] at hbody
    | unselected value route write=>
      simp only [kind,List.mem_cons,List.not_mem_nil,or_false] at hbody
      rcases hbody with rfl|rfl
      · exact .input 28 route
      · exact .output 37 write
    | selected value route history write=>
      simp only [kind,List.mem_append,List.mem_singleton] at hbody
      rcases hbody with (rfl|hhistory)|rfl
      · exact .input 28 route
      · obtain ⟨point,access,rfl,hl,hu⟩:=history_event_range p thread 39 history event hhistory
        exact .input point access
      · exact .output _ write
  · exact .exited _

theorem data_events_program_owner (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (member : event∈d.events p thread)
    (point : ProgramPoint) (hp : event.programPoint=some point) :
    point.thread=(geometry p).threadId thread ∧ point.slot=0 ∧ point.phase=0:=by
  cases data_event_cases p thread d event member <;> cases hp <;> exact ⟨rfl,rfl,rfl⟩
theorem data_events_basic (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (member : event∈d.events p thread) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false:=by
  cases data_event_cases p thread d event member <;>
    simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,
      parameterEvent,inputEvent,outputEvent,exitEvent,EventOrigin.participant]

#print axioms history_event_range
#print axioms history_events_increasing
#print axioms data_event_cases
#print axioms data_events_program_owner
#print axioms data_events_basic
end MoEExperts
