import Common.PTX.Composition.ProtocolView
import Common.Proof.Execution.Trace.RunEventRules

namespace PTX.Model
universe u

/-- Provenance only:every event retains its actual launch. No event order,
memory value,protocol match or consistency assumption is asserted here. -/
def EventsInLaunch {Byte : Type u} (launch : LaunchId) (events : List (Event Byte)) : Prop :=
  ∀ event∈events,event.origin.owningLaunch=launch

theorem EventsInLaunch.append {Byte : Type u} {launch : LaunchId}
    {first last : List (Event Byte)} (left : EventsInLaunch launch first)
    (right : EventsInLaunch launch last) : EventsInLaunch launch (first++last) := by
  intro event member
  rcases List.mem_append.mp member with before | after
  · exact left event before
  · exact right event after

namespace MachineState
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem events_in_launch_of_equal (launch : LaunchId) (s next : MachineState)
    (events : next.events=s.events) (prior : EventsInLaunch launch s.events) :
    EventsInLaunch launch next.events := by
  simpa only [events] using prior

theorem events_in_launch_of_append (launch : LaunchId) (s next : MachineState)
    (fresh : List (Event SymbolicByte)) (events : next.events=s.events++fresh)
    (prior : EventsInLaunch launch s.events) (added : EventsInLaunch launch fresh) :
    EventsInLaunch launch next.events := by
  rw [events]
  exact prior.append added

theorem program_singleton_in_launch (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (instruction slot phase : Nat) (kind : EventKind SymbolicByte) :
    EventsInLaunch geometry.launch
      [⟨.program ⟨geometry.threadId thread,instruction,slot,phase⟩,kind⟩] := by
  intro event member
  rw [List.mem_singleton.mp member]
  exact geometry.threadId_launch thread

theorem asynchronous_singleton_in_launch (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (instruction agent slot : Nat) (kind : EventKind SymbolicByte) :
    EventsInLaunch geometry.launch
      [⟨.asynchronous (geometry.threadId thread) instruction agent slot,kind⟩] := by
  intro event member
  rw [List.mem_singleton.mp member]
  exact geometry.threadId_launch thread

theorem emitKinds_events_in_launch (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (kinds : List (EventKind SymbolicByte))
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch ((s.emitKinds geometry thread kinds).advance).events := by
  apply prior.append
  intro event member
  obtain ⟨⟨kind,slot⟩,inside,same⟩:=List.mem_map.mp member
  subst event
  exact geometry.threadId_launch thread

private theorem launch_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (success : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases success
  | ok result=>exact ⟨result,rfl,success⟩
private theorem launch_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl
private theorem launch_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

theorem readMoveOperand_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (operand : Operand) (value : Scalar)
    (success : s.readMoveOperand geometry thread oracle operand=.ok (value,next))
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  cases operand with
  | register register=>
    simp only [readMoveOperand] at success
    obtain ⟨v,_,success⟩:=launch_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at success
    cases success.2
    exact prior
  | immediate immediate=>
    simp only [readMoveOperand] at success
    obtain ⟨v,_,success⟩:=launch_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at success
    cases success.2
    exact prior
  | special register=>
    cases register
    all_goals simp only [readMoveOperand] at success
    all_goals obtain ⟨v,read,success⟩:=launch_bind_success _ _ _ success
    all_goals simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at success
    all_goals cases success.2
    all_goals first
      | exact prior
      | exact prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)

theorem evalScalar_events_in_launch (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle) (opcode : ScalarOpcode)
    (success : s.evalScalar geometry thread profile oracle opcode=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  cases opcode <;> simp only [evalScalar] at success
  case move type dst source=>
    obtain ⟨⟨v,state⟩,read,success⟩:=launch_bind_success _ _ _ success
    obtain ⟨checked,_,success⟩:=launch_bind_success _ _ _ success
    have frame:=writeInputValue_frame state.advance next source type dst checked _ success
    exact events_in_launch_of_equal _ _ _ frame.2.2.2.2.1
      (readMoveOperand_events_in_launch s state geometry thread oracle source v read prior)
  case integerConvert conversion dst source=>
    obtain ⟨⟨v,state⟩,read,success⟩:=launch_bind_success _ _ _ success
    obtain ⟨checked,_,success⟩:=launch_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst next
    simpa only [writeMemoryValue_events,advance] using
      readMoveOperand_events_in_launch s state geometry thread oracle source v read prior
  case integerBinary op signed width dst a b=>
    split at success
    all_goals
      obtain ⟨av,_,success⟩:=launch_bind_success _ _ _ success
      obtain ⟨ab,_,success⟩:=launch_bind_success _ _ _ success
      obtain ⟨bv,_,success⟩:=launch_bind_success _ _ _ success
      obtain ⟨bb,_,success⟩:=launch_bind_success _ _ _ success
      obtain ⟨⟨result,state⟩,chosen,success⟩:=launch_bind_success _ _ _ success
      simp only [pure,Except.pure,Except.ok.injEq] at success
      subst next
      have events:=chooseInteger_events_eq s.advance state oracle _ result chosen
      simpa only [writeInteger16,writeIntegerResult_events,writeMemoryValue_events,
        write,advance,events] using prior
  case select type dst a b predicate=>
    obtain ⟨av,_,success⟩:=launch_bind_success _ _ _ success
    obtain ⟨checkedA,_,success⟩:=launch_bind_success _ _ _ success
    obtain ⟨bv,_,success⟩:=launch_bind_success _ _ _ success
    obtain ⟨checkedB,_,success⟩:=launch_bind_success _ _ _ success
    obtain ⟨choice,_,success⟩:=launch_bind_success _ _ _ success
    have frame:=writeInputValue_frame s.advance next _ type dst _ _ success
    exact events_in_launch_of_equal _ _ _ frame.2.2.2.2.1 prior
  case exit=>
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst next
    exact prior.append (program_singleton_in_launch geometry thread s.instruction 0 0 _)
  all_goals
    repeat' first
      | contradiction
      | fail_if_no_progress simp only [launch_error_bind,launch_throw] at success
      | obtain ⟨value,readValue,success⟩:=launch_bind_success _ _ _ success
      | split at success
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at success
  all_goals subst next
  all_goals simpa only [writeInteger16,writeIntegerResult_events,write,advance] using prior

#print axioms evalScalar_events_in_launch
end MachineState
end PTX.Model
