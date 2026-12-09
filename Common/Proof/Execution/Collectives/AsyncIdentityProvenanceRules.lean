import Common.Proof.Execution.Trace.ProgramIdentityRules
import Common.PTX.MemoryModel.Protocols.AsyncGroups
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A source-list membership predicate; it introduces no order edge. -/
def IssueIn (events : List (Event SymbolicByte)) (point : ProgramPoint) (record : AsyncIssueRecord) : Prop:=
  ⟨.program point,.asyncIssue record⟩∈events

/-- Source provenance sufficient to lift the original AsyncIdentityRules.
It is proof evidence, not an instruction-admission or consistency predicate. -/
structure AsyncIdentityProvenance (events : List (Event SymbolicByte)) : Prop where
  owner : ∀ point record,IssueIn events point record →
    record.identity.issuer=point.thread ∧ record.identity.instruction=point.instruction
  unique : ∀ point actual first last,IssueIn events point first → IssueIn events actual last →
    first.identity=last.identity → point=actual
  known : ∀ event∈events,∀ identity,event.origin.asyncIdentity?=some identity →
    ∃ point record,IssueIn events point record ∧ record.identity=identity

theorem AsyncIdentityProvenance.of_no_async (events : List (Event SymbolicByte))
    (noIssue : ∀ point record,¬IssueIn events point record)
    (noAsync : ∀ event∈events,event.origin.asyncIdentity?=none) : AsyncIdentityProvenance events:=by
  refine ⟨?_,?_,?_⟩
  · intro point record member;exact False.elim (noIssue point record member)
  · intro point actual first last member;exact False.elim (noIssue point first member)
  · intro event member identity origin
    rw [noAsync event member] at origin;cases origin

/-- Old and fresh issue identities are separated by their actual dynamic
instruction clocks. Fresh data effects must supply real issue membership. -/
theorem AsyncIdentityProvenance.append (first fresh : List (Event SymbolicByte))
    (instruction : Nat) (old : AsyncIdentityProvenance first) (new : AsyncIdentityProvenance fresh)
    (oldClock : ∀ point record,IssueIn first point record → point.instruction < instruction)
    (newClock : ∀ point record,IssueIn fresh point record → point.instruction=instruction) :
    AsyncIdentityProvenance (first++fresh):=by
  refine ⟨?_,?_,?_⟩
  · intro point record member
    rcases List.mem_append.mp member with prior | later
    · exact old.owner point record prior
    · exact new.owner point record later
  · intro point actual left right leftMember rightMember identity
    rcases List.mem_append.mp leftMember with oldLeft | newLeft
    · rcases List.mem_append.mp rightMember with oldRight | newRight
      · exact old.unique point actual left right oldLeft oldRight identity
      · have bound:=oldClock point left oldLeft
        have clock:=newClock actual right newRight
        have leftOwner:=(old.owner point left oldLeft).2
        have rightOwner:=(new.owner actual right newRight).2
        have same:=congrArg AsyncIdentity.instruction identity
        omega
    · rcases List.mem_append.mp rightMember with oldRight | newRight
      · have bound:=oldClock actual right oldRight
        have clock:=newClock point left newLeft
        have leftOwner:=(new.owner point left newLeft).2
        have rightOwner:=(old.owner actual right oldRight).2
        have same:=congrArg AsyncIdentity.instruction identity
        omega
      · exact new.unique point actual left right newLeft newRight identity
  · intro event member identity origin
    rcases List.mem_append.mp member with prior | later
    · obtain ⟨point,record,issue,same⟩:=old.known event prior identity origin
      exact ⟨point,record,List.mem_append_left _ issue,same⟩
    · obtain ⟨point,record,issue,same⟩:=new.known event later identity origin
      exact ⟨point,record,List.mem_append_right _ issue,same⟩

theorem AsyncIdentityProvenance.append_at_state (state : MachineState)
    (fresh : List (Event SymbolicByte)) (thread : ThreadId)
    (points : StateProgramIdentity thread state)
    (old : AsyncIdentityProvenance state.events) (new : AsyncIdentityProvenance fresh)
    (clock : ∀ point record,IssueIn fresh point record → point.instruction=state.instruction) :
    AsyncIdentityProvenance (state.events++fresh):=by
  apply old.append state.events fresh state.instruction new
  · intro point record member
    apply points.before point
    exact List.mem_filterMap.mpr ⟨⟨.program point,.asyncIssue record⟩,member,rfl⟩
  · exact clock

#print axioms AsyncIdentityProvenance.of_no_async
#print axioms AsyncIdentityProvenance.append
#print axioms AsyncIdentityProvenance.append_at_state
end PTX.Model
