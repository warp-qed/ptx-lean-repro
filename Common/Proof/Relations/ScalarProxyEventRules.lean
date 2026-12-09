import Common.Proof.Execution.State.ScalarStateRules

namespace PTX.Model.Event
/-- Proof-side projection of fence records;does not change runtime event lookup. -/
def rawProxyFence? {Byte : Type} (event : Event Byte) : Option ProxyFence :=
  match event.kind with | .proxyFence fence=>some fence | _=>none
end PTX.Model.Event
namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem scalar_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl
private theorem scalar_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl


/-- Actual scalar execution cannot forge a proxy-fence record. -/
def NoNewProxyFenceEvents (s next : MachineState) : Prop :=
  ∀ event operation,event∈next.events → event.rawProxyFence?=some operation → event∈s.events

private theorem frame_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem proxy_fence_events_of_equal (s next : MachineState) (h : next.events=s.events) :
    NoNewProxyFenceEvents s next := by
  intro event operation he hm
  simpa only [h] using he

theorem proxy_fence_events_of_nonproxy_append (s next : MachineState)
    (tail : List (Event SymbolicByte)) (h : next.events=s.events++tail)
    (hnone : ∀ event∈tail,event.rawProxyFence?=none) : NoNewProxyFenceEvents s next := by
  intro event operation he hm
  rw [h] at he
  rcases List.mem_append.mp he with old | fresh
  · exact old
  · rw [hnone event fresh] at hm
    cases hm

theorem readMoveOperand_no_new_proxy_fences (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (O : Oracle) (operand : Operand) (value : Scalar)
    (h : s.readMoveOperand geometry thread O operand=.ok (value,next)) :
    NoNewProxyFenceEvents s next := by
  cases operand with
  | register register=>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩:=frame_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    exact proxy_fence_events_of_equal _ _ rfl
  | immediate immediate=>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩:=frame_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    exact proxy_fence_events_of_equal _ _ rfl
  | special register=>
    cases register
    all_goals simp only [readMoveOperand] at h
    all_goals obtain ⟨v,hv,h⟩:=frame_bind_success _ _ _ h
    all_goals simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    all_goals cases h.2
    all_goals first
      | exact proxy_fence_events_of_equal _ _ rfl
      | apply proxy_fence_events_of_nonproxy_append _ _ _ rfl
        intro event he
        simp only [List.mem_singleton] at he
        subst event
        rfl

theorem evalScalar_no_new_proxy_fences (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (O : Oracle) (opcode : ScalarOpcode)
    (h : s.evalScalar geometry thread profile O opcode=.ok next) :
    NoNewProxyFenceEvents s next := by
  cases opcode <;> simp only [evalScalar] at h
  case move type dst source=>
    obtain ⟨⟨v,state⟩,hsource,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=frame_bind_success _ _ _ h
    have frame:=writeInputValue_frame state.advance next source type dst checked _ h
    have previous:=readMoveOperand_no_new_proxy_fences s state geometry thread O source v hsource
    intro event operation member memory
    apply previous event operation _ memory
    simpa only [frame.2.2.2.2.1,advance] using member
  case integerConvert conversion dst source=>
    obtain ⟨⟨v,state⟩,hsource,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=frame_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    simpa only [NoNewProxyFenceEvents,writeMemoryValue_events,advance] using
      readMoveOperand_no_new_proxy_fences s state geometry thread O source v hsource
  case integerBinary op signed width dst a b=>
    split at h
    all_goals
      obtain ⟨av,_,h⟩:=frame_bind_success _ _ _ h
      obtain ⟨ab,_,h⟩:=frame_bind_success _ _ _ h
      obtain ⟨bv,_,h⟩:=frame_bind_success _ _ _ h
      obtain ⟨bb,_,h⟩:=frame_bind_success _ _ _ h
      obtain ⟨⟨result,state⟩,hchoose,h⟩:=frame_bind_success _ _ _ h
      simp only [pure,Except.pure,Except.ok.injEq] at h
      subst next
      apply proxy_fence_events_of_equal
      have events:=chooseInteger_events_eq s.advance state O _ result hchoose
      simpa only [writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,writeMemoryValue_events,write,advance] using events
  case select type dst a b predicate=>
    obtain ⟨av,_,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨checkedA,_,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨bv,_,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨checkedB,_,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨choice,_,h⟩:=frame_bind_success _ _ _ h
    have frame:=writeInputValue_frame s.advance next _ type dst _ _ h
    exact proxy_fence_events_of_equal _ _ frame.2.2.2.2.1
  case exit=>
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    apply proxy_fence_events_of_nonproxy_append _ _ _ rfl
    intro event he
    simp only [List.mem_singleton] at he
    subst event
    rfl
  all_goals
    repeat' first
      | contradiction
      | fail_if_no_progress simp only [scalar_error_bind,scalar_throw] at h
      | obtain ⟨value,hvalue,h⟩:=frame_bind_success _ _ _ h
      | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals apply proxy_fence_events_of_equal
  all_goals simp [writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,write,advance]

#print axioms proxy_fence_events_of_equal
#print axioms proxy_fence_events_of_nonproxy_append
#print axioms readMoveOperand_no_new_proxy_fences
#print axioms evalScalar_no_new_proxy_fences
end PTX.Model.MachineState
