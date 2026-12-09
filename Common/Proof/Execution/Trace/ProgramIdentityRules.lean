import Common.PTX.Execution.Unified
import Mathlib.Data.List.Nodup
namespace PTX.Model

/-- Projection of identities only. Enumeration order below proves absence
of duplicate identities;it supplies no PO/SW/causality edge. -/
def programPoints (events : List (Event SymbolicByte)) : List ProgramPoint:=
  events.filterMap Event.programPoint

structure StateProgramIdentity (thread : ThreadId) (state : MachineState) : Prop where
  nodup : (programPoints state.events).Nodup
  owner : ∀ point∈programPoints state.events,point.thread=thread
  before : ∀ point∈programPoints state.events,point.instruction<state.instruction
  returns : ∀ event∈state.events,∀ (point : ProgramPoint) (use : BarrierUse),
    event=⟨.program point,.barrierReturn use⟩ → point.slot=1 ∧ point.phase=1

theorem programPoints_append (first last : List (Event SymbolicByte)) :
    programPoints (first++last)=programPoints first++programPoints last:=
  List.filterMap_append

theorem state_program_identity_of_events_equal (thread : ThreadId) (first last : MachineState)
    (events : last.events=first.events) (clock : first.instruction ≤ last.instruction)
    (property : StateProgramIdentity thread first) : StateProgramIdentity thread last:=by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [events] using property.nodup
  · simpa only [events] using property.owner
  · intro point member
    rw [events] at member
    have before:=property.before point member
    omega
  · simpa only [events] using property.returns

/-- Fresh instruction identities are disjoint from all older identities
because their dynamic instruction index is newer. Fresh slots and return
metadata must still be proved by the caller from its actual evaluator. -/
theorem state_program_identity_append (thread : ThreadId) (first last : MachineState)
    (fresh : List (Event SymbolicByte)) (events : last.events=first.events++fresh)
    (clock : first.instruction ≤ last.instruction) (property : StateProgramIdentity thread first)
    (freshNodup : (programPoints fresh).Nodup)
    (freshOwner : ∀ point∈programPoints fresh,point.thread=thread)
    (freshAfter : ∀ point∈programPoints fresh,first.instruction ≤ point.instruction)
    (freshBefore : ∀ point∈programPoints fresh,point.instruction<last.instruction)
    (freshReturns : ∀ event∈fresh,∀ (point : ProgramPoint) (use : BarrierUse),
      event=⟨.program point,.barrierReturn use⟩ → point.slot=1 ∧ point.phase=1) :
    StateProgramIdentity thread last:=by
  have projected : programPoints last.events=programPoints first.events++programPoints fresh:=by
    rw [events,programPoints_append]
  refine ⟨?_,?_,?_,?_⟩
  · rw [projected]
    apply List.nodup_append.mpr
    refine ⟨property.nodup,freshNodup,?_⟩
    intro old oldMember new newMember equal
    have older:=property.before old oldMember
    have newer:=freshAfter new newMember
    subst new
    omega
  · intro point member
    rw [projected] at member
    rcases List.mem_append.mp member with old | new
    · exact property.owner point old
    · exact freshOwner point new
  · intro point member
    rw [projected] at member
    rcases List.mem_append.mp member with old | new
    · have before:=property.before point old
      omega
    · exact freshBefore point new
  · intro event member point use equal
    rw [events] at member
    rcases List.mem_append.mp member with old | new
    · exact property.returns event old point use equal
    · exact freshReturns event new point use equal

#print axioms programPoints_append
#print axioms state_program_identity_of_events_equal
#print axioms state_program_identity_append
end PTX.Model
