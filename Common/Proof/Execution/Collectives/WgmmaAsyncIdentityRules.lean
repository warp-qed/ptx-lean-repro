import Common.Proof.Execution.Collectives.AsyncIdentityBuilderRules
import Common.Proof.Execution.Trace.ProgramIdentityAsyncRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem identity_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value:=by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem readWgmmaA_async_identity (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    ∀ event∈result.events,event.origin.asyncIdentity?=some ⟨geometry.threadId thread,s.instruction,0⟩:=by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,readValues,success⟩:=identity_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member;cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=identity_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=identity_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=identity_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    rfl

theorem WgmmaData.async_identity {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (O : Oracle)
    (points : StateProgramIdentity (geometry.threadId thread) s)
    (property : AsyncIdentityProvenance s.events)
    (valid : data.Valid s next geometry thread environment O) :
    AsyncIdentityProvenance next.events:=by
  let effects:=data.a.events++data.bEvents s geometry thread
  have effectIdentity : ∀ event∈effects,event.origin.asyncIdentity?=some ⟨geometry.threadId thread,s.instruction,0⟩:=by
    intro event member
    rcases List.mem_append.mp member with aRead | bRead
    · exact readWgmmaA_async_identity s geometry thread environment O spec data.a valid.aInputs event aRead
    · obtain ⟨i,here,rfl⟩:=List.mem_map.mp bRead
      rfl
  let issuePoint : ProgramPoint:=⟨geometry.threadId thread,s.instruction,1,0⟩
  let record : AsyncIssueRecord:=⟨⟨geometry.threadId thread,s.instruction,0⟩,.group .wgmma⟩
  have noEffects:=no_issue_of_async_origin effects (by intro event member;exact ⟨_,effectIdentity event member⟩)
  have issued:=AsyncIdentityProvenance.issues_and_effects [(issuePoint,record)] effects
    (by intro point actual member;have eq:=List.mem_singleton.mp member;cases eq;exact ⟨rfl,rfl⟩)
    (by
      intro point actual first last left right same
      have le:=List.mem_singleton.mp left;have re:=List.mem_singleton.mp right
      cases le;cases re;rfl)
    noEffects
    (by intro event member identity origin;exact ⟨issuePoint,record,by simp,
      Option.some.inj ((effectIdentity event member).symm.trans origin)⟩)
  have noOperationIssue : ∀ point record,¬IssueIn [data.operation s geometry thread] point record:=by
    intro point record member
    have eq:=List.mem_singleton.mp member
    have kindEq:=congrArg Event.kind eq
    cases kindEq
  have operation:=AsyncIdentityProvenance.of_no_async [data.operation s geometry thread] noOperationIssue
    (by intro event member;rw [List.mem_singleton.mp member];rfl)
  have fresh:=AsyncIdentityProvenance.append [data.operation s geometry thread]
    (issueEvents [(issuePoint,record)]++effects) s.instruction operation issued
    (by intro point record member;exact False.elim (noOperationIssue point record member))
    (by
      intro point actual member
      rcases List.mem_append.mp member with issue | effect
      · have eq:=List.mem_singleton.mp ((issue_in_issueEvents [(issuePoint,record)] point actual).mp issue)
        cases eq;rfl
      · exact False.elim (noEffects point actual effect))
  have eventEq : next.events=s.events++([data.operation s geometry thread]++
      (issueEvents [(issuePoint,record)]++effects)):=by
    rw [valid.nextState,data.emitted_events]
    simp only [effects,issueEvents,List.map_cons,List.map_nil,WgmmaData.issue,issuePoint,record,
      List.singleton_append,List.cons_append,List.nil_append,List.append_assoc]
  rw [eventEq]
  apply AsyncIdentityProvenance.append_at_state s _ (geometry.threadId thread) points property fresh
  intro point actual member
  rcases List.mem_append.mp member with operationMember | issuedMember
  · exact False.elim (noOperationIssue point actual operationMember)
  · rcases List.mem_append.mp issuedMember with issue | effect
    · have eq:=List.mem_singleton.mp ((issue_in_issueEvents [(issuePoint,record)] point actual).mp issue)
      cases eq;rfl
    · exact False.elim (noEffects point actual effect)

#print axioms readWgmmaA_async_identity
#print axioms WgmmaData.async_identity
end PTX.Model.MachineState
