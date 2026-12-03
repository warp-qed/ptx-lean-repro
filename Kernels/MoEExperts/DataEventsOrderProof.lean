import Kernels.MoEExperts.ThreadEventStructureProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem data_events_increasing (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData) :
    (d.events p thread).Pairwise sameThreadIncreasing:=by
  cases kind : d.outcome with
  | rowInactive=>
    simp [ThreadData.events,ThreadData.exitInstruction,kind,List.finRange,sameThreadIncreasing,
      parameterEvent,inputEvent,outputEvent,exitEvent,Event.programPoint,EventOrigin.programPoint]
  | colInactive=>
    simp [ThreadData.events,ThreadData.exitInstruction,kind,List.finRange,sameThreadIncreasing,
      parameterEvent,inputEvent,outputEvent,exitEvent,Event.programPoint,EventOrigin.programPoint]
  | unselected value route write=>
    simp [ThreadData.events,ThreadData.exitInstruction,kind,List.finRange,sameThreadIncreasing,
      parameterEvent,inputEvent,routeEvent,outputEvent,exitEvent,Event.programPoint,EventOrigin.programPoint]
  | selected value route history write=>
    let firstEvents : List (Event SymbolicByte):=
      [⟨.program ⟨(geometry p).threadId thread,0,0,0⟩,.threadStart⟩]++
      (List.finRange 9).map (fun slot=>parameterEvent p thread slot (d.answers slot).encoded (d.answers slot).size)++
      [routeEvent p thread 28 route]
    let lastEvents : List (Event SymbolicByte):=
      historyEvents p thread 39 history++
      [outputEvent p thread (46+9*history.length) write,exitEvent p thread (47+9*history.length)]
    have firstIncreasing : firstEvents.Pairwise sameThreadIncreasing:=by
      simp [firstEvents,List.finRange,sameThreadIncreasing,parameterEvent,routeEvent,
        Event.programPoint,EventOrigin.programPoint]
    have firstRange (event : Event SymbolicByte) (member : event∈firstEvents)
        (point : ProgramPoint) (hp : event.programPoint=some point) : point.instruction≤28:=by
      simp only [firstEvents,List.mem_append,List.mem_singleton] at member
      rcases member with (rfl|hparam)|rfl
      · cases hp;change 0≤28;decide
      · obtain ⟨slot,_,rfl⟩:=List.mem_map.mp hparam
        cases hp
        have bound:=slot.isLt
        change slot.val+1≤28
        omega
      · cases hp;change 28≤28;decide
    have lastRange (event : Event SymbolicByte) (member : event∈lastEvents)
        (point : ProgramPoint) (hp : event.programPoint=some point) : 41≤point.instruction:=by
      simp only [lastEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with hhistory|rfl|rfl
      · obtain ⟨clock,access,rfl,lower,upper⟩:=history_event_range p thread 39 history event hhistory
        cases hp
        exact lower
      · cases hp;change 41≤46+9*history.length;omega
      · cases hp;change 41≤47+9*history.length;omega
    have lastIncreasing : lastEvents.Pairwise sameThreadIncreasing:=by
      apply List.pairwise_append.mpr
      refine ⟨history_events_increasing p thread 39 history,?_,?_⟩
      · simp [sameThreadIncreasing,outputEvent,exitEvent,Event.programPoint,EventOrigin.programPoint]
      · intro x hx y hy first last hfirst hlast heq
        obtain ⟨clock,access,rfl,lower,upper⟩:=history_event_range p thread 39 history x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl|rfl <;> cases hfirst <;> cases hlast <;> dsimp only at ⊢ <;> omega
    have events : d.events p thread=firstEvents++lastEvents:=by
      simp [ThreadData.events,ThreadData.exitInstruction,kind,firstEvents,lastEvents,List.append_assoc]
    rw [events]
    apply List.pairwise_append.mpr
    refine ⟨firstIncreasing,lastIncreasing,?_⟩
    intro x hx y hy first last hfirst hlast heq
    have upper:=firstRange x hx first hfirst
    have lower:=lastRange y hy last hlast
    omega

#print axioms data_events_increasing
end MoEExperts
