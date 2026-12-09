import Common.Proof.Execution.Collectives.TmaAsyncIdentityRules
import Common.Proof.Execution.Collectives.WgmmaAsyncIdentityRules
import Common.Proof.Execution.Trace.ProgramIdentityControlRules
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Two source invariants combined for real evaluator induction.
No acceptance condition or additional memory edge is introduced. -/
abbrev StateSourceIdentity (thread : ThreadId) (state : MachineState) : Prop:=
  StateProgramIdentity thread state ∧ AsyncIdentityProvenance state.events

theorem state_source_identity_of_events_equal (thread : ThreadId) (first last : MachineState)
    (events : last.events=first.events) (clock : first.instruction ≤ last.instruction)
    (property : StateSourceIdentity thread first) : StateSourceIdentity thread last:=
  ⟨state_program_identity_of_events_equal thread first last events clock property.1,
   by simpa only [events] using property.2⟩

namespace MachineState
theorem initial_source_identity (geometry : LaunchGeometry) (thread : ThreadCoord geometry) :
    StateSourceIdentity (geometry.threadId thread) (initial geometry thread):=by
  refine ⟨initial_program_identity geometry thread,?_⟩
  apply AsyncIdentityProvenance.of_no_async
  · intro point record member
    change _∈[_] at member
    have equal:=List.mem_singleton.mp member
    cases equal
  · intro event member
    change _∈[_] at member
    rw [List.mem_singleton.mp member]
    rfl

theorem emit_one_source_identity (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (kind : EventKind SymbolicByte)
    (property : StateSourceIdentity (geometry.threadId thread) s)
    (noReturn : ∀ use,kind≠.barrierReturn use) (noIssue : ∀ record,kind≠.asyncIssue record) :
    StateSourceIdentity (geometry.threadId thread) ((s.emitKinds geometry thread [kind]).advance):=by
  refine ⟨emit_one_program_identity s geometry thread kind property.1 noReturn,?_⟩
  change AsyncIdentityProvenance (s.events++[⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,kind⟩])
  have noFreshIssue : ∀ point record,¬IssueIn [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,kind⟩] point record:=by
    intro point record member
    have equal:=List.mem_singleton.mp member
    exact noIssue record (congrArg Event.kind equal).symm
  apply AsyncIdentityProvenance.append_at_state s _ (geometry.threadId thread) property.1 property.2
    (AsyncIdentityProvenance.of_no_async _ noFreshIssue (by intro event member;rw [List.mem_singleton.mp member];rfl))
  intro point record member;exact False.elim (noFreshIssue point record member)

theorem emit_two_source_identity (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (first second : EventKind SymbolicByte)
    (property : StateSourceIdentity (geometry.threadId thread) s)
    (noFirstReturn : ∀ use,first≠.barrierReturn use)
    (noIssues : ∀ record,first≠.asyncIssue record ∧ second≠.asyncIssue record) :
    StateSourceIdentity (geometry.threadId thread) ((s.emitKinds geometry thread [first,second]).advance):=by
  refine ⟨emit_two_program_identity s geometry thread first second property.1 noFirstReturn,?_⟩
  let fresh : List (Event SymbolicByte):=
    [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,first⟩,
     ⟨.program ⟨geometry.threadId thread,s.instruction,1,1⟩,second⟩]
  change AsyncIdentityProvenance (s.events++fresh)
  have noFreshIssue : ∀ point record,¬IssueIn fresh point record:=by
    intro point record member
    change _∈[_,_] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with left | right
    · exact (noIssues record).1 (congrArg Event.kind left).symm
    · exact (noIssues record).2 (congrArg Event.kind right).symm
  apply AsyncIdentityProvenance.append_at_state s fresh (geometry.threadId thread) property.1 property.2
    (AsyncIdentityProvenance.of_no_async fresh noFreshIssue (by
      intro event member
      simp only [fresh,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl <;> rfl))
  intro point record member;exact False.elim (noFreshIssue point record member)

theorem source_identity_after_tma (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (O : Oracle) (spec : Tma2DInstruction)
    (property : StateSourceIdentity (geometry.threadId thread) s)
    (success : s.evalTma2D geometry thread memory O spec=.ok next) :
    StateSourceIdentity (geometry.threadId thread) next:=
  ⟨program_identity_after_tma s next geometry thread memory O spec property.1 success,
   async_identity_after_tma s next geometry thread memory O spec property.1 property.2 success⟩

theorem WgmmaData.source_identity {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (O : Oracle) (property : StateSourceIdentity (geometry.threadId thread) s)
    (valid : data.Valid s next geometry thread memory O) : StateSourceIdentity (geometry.threadId thread) next:=
  ⟨data.program_identity s next geometry thread memory O property.1 valid,
   data.async_identity s next geometry thread memory O property.1 property.2 valid⟩
#print axioms initial_source_identity
#print axioms emit_one_source_identity
#print axioms emit_two_source_identity
#print axioms source_identity_after_tma
#print axioms WgmmaData.source_identity
end MachineState
end PTX.Model
