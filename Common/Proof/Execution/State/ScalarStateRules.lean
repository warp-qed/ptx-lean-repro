import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Trace.RunEventRules
namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem scalar_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl
private theorem scalar_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl


/-- Scalar execution may emit placement/exit events but creates no memory event.
Existing-prefix inclusion is separately established by evalScalar_events_extend. -/
def NoNewMemoryEvents (s next : MachineState) : Prop :=
  ∀ event operation,event∈next.events → event.memory?=some operation → event∈s.events

private theorem frame_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem memory_events_of_equal (s next : MachineState) (h : next.events=s.events) :
    NoNewMemoryEvents s next := by
  intro event operation he hm
  simpa only [h] using he

theorem memory_events_of_nonmemory_append (s next : MachineState)
    (tail : List (Event SymbolicByte)) (h : next.events=s.events++tail)
    (hnone : ∀ event∈tail,event.memory?=none) : NoNewMemoryEvents s next := by
  intro event operation he hm
  rw [h] at he
  rcases List.mem_append.mp he with old | fresh
  · exact old
  · rw [hnone event fresh] at hm
    cases hm

theorem readMoveOperand_no_new_memory (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (O : Oracle) (operand : Operand) (value : Scalar)
    (h : s.readMoveOperand geometry thread O operand=.ok (value,next)) :
    NoNewMemoryEvents s next := by
  cases operand with
  | register register=>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩:=frame_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    exact memory_events_of_equal _ _ rfl
  | immediate immediate=>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩:=frame_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    exact memory_events_of_equal _ _ rfl
  | special register=>
    cases register
    all_goals simp only [readMoveOperand] at h
    all_goals obtain ⟨v,hv,h⟩:=frame_bind_success _ _ _ h
    all_goals simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    all_goals cases h.2
    all_goals first
      | exact memory_events_of_equal _ _ rfl
      | apply memory_events_of_nonmemory_append _ _ _ rfl
        intro event he
        simp only [List.mem_singleton] at he
        subst event
        rfl

theorem evalScalar_no_new_memory (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (O : Oracle) (opcode : ScalarOpcode)
    (h : s.evalScalar geometry thread profile O opcode=.ok next) :
    NoNewMemoryEvents s next := by
  cases opcode <;> simp only [evalScalar] at h
  case move type dst source=>
    obtain ⟨⟨v,state⟩,hsource,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=frame_bind_success _ _ _ h
    have frame:=writeInputValue_frame state.advance next source type dst checked _ h
    have previous:=readMoveOperand_no_new_memory s state geometry thread O source v hsource
    intro event operation member memory
    apply previous event operation _ memory
    simpa only [frame.2.2.2.2.1,advance] using member
  case integerConvert conversion dst source=>
    obtain ⟨⟨v,state⟩,hsource,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=frame_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    simpa only [NoNewMemoryEvents,writeMemoryValue_events,advance] using
      readMoveOperand_no_new_memory s state geometry thread O source v hsource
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
      apply memory_events_of_equal
      have events:=chooseInteger_events_eq s.advance state O _ result hchoose
      simpa only [writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,writeMemoryValue_events,write,advance] using events
  case select type dst a b predicate=>
    obtain ⟨av,_,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨checkedA,_,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨bv,_,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨checkedB,_,h⟩:=frame_bind_success _ _ _ h
    obtain ⟨choice,_,h⟩:=frame_bind_success _ _ _ h
    have frame:=writeInputValue_frame s.advance next _ type dst _ _ h
    exact memory_events_of_equal _ _ frame.2.2.2.2.1
  case exit=>
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    apply memory_events_of_nonmemory_append _ _ _ rfl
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
  all_goals apply memory_events_of_equal
  all_goals simp [writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,write,advance]

#print axioms memory_events_of_equal
#print axioms memory_events_of_nonmemory_append
#print axioms readMoveOperand_no_new_memory
#print axioms evalScalar_no_new_memory
end PTX.Model.MachineState

namespace PTX.Model.MachineState
private theorem control_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem chooseInteger_control_eq (s next : MachineState) (O : Oracle)
    {width : Nat} (outcome : IntegerOutcome width) (value : BitVec width)
    (h : s.chooseInteger O outcome=.ok (value,next)) :
    next.pc=s.pc ∧ next.instruction=s.instruction ∧ next.status=s.status := by
  cases outcome with
  | value result=>
    simp only [chooseInteger,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    exact ⟨rfl,rfl,rfl⟩
  | unspecified=>
    cases he : (readOracle O s.query >>= bits width) with
    | error fault=>simp [chooseInteger,he] at h
    | ok result=>
      simp only [chooseInteger,he,Except.ok.injEq,Prod.mk.injEq] at h
      cases h.2
      exact ⟨rfl,rfl,rfl⟩

theorem readMoveOperand_control_eq (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (O : Oracle) (operand : Operand) (value : Scalar)
    (h : s.readMoveOperand geometry thread O operand=.ok (value,next)) :
    next.pc=s.pc ∧ next.instruction=s.instruction ∧ next.status=s.status := by
  cases operand with
  | register register=>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩:=control_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    exact ⟨rfl,rfl,rfl⟩
  | immediate immediate=>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩:=control_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    exact ⟨rfl,rfl,rfl⟩
  | special register=>
    cases register
    all_goals simp only [readMoveOperand] at h
    all_goals obtain ⟨v,hv,h⟩:=control_bind_success _ _ _ h
    all_goals simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    all_goals cases h.2
    all_goals exact ⟨rfl,rfl,rfl⟩

def scalarNextPC (opcode : ScalarOpcode) (pc : Nat) : Nat :=
  match opcode with | .branch target=>target | _=>pc+1
def scalarNextStatus (opcode : ScalarOpcode) (status : MachineStatus) : MachineStatus :=
  match opcode with | .exit=>.exited | _=>status

theorem evalScalar_control_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (O : Oracle) (opcode : ScalarOpcode)
    (h : s.evalScalar geometry thread profile O opcode=.ok next) :
    next.pc=scalarNextPC opcode s.pc ∧ next.instruction=s.instruction+1 ∧
      next.status=scalarNextStatus opcode s.status := by
  cases opcode <;> simp only [evalScalar] at h
  case move type dst source=>
    obtain ⟨⟨v,state⟩,hsource,h⟩:=control_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=control_bind_success _ _ _ h
    have frame:=writeInputValue_frame state.advance next source type dst checked _ h
    obtain ⟨hp,hi,hs⟩:=readMoveOperand_control_eq s state geometry thread O source v hsource
    exact ⟨frame.1.trans (congrArg (·+1) hp),
      frame.2.1.trans (congrArg (·+1) hi),frame.2.2.1.trans hs⟩
  case integerConvert conversion dst source=>
    obtain ⟨⟨v,state⟩,hsource,h⟩:=control_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=control_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    obtain ⟨hp,hi,hs⟩:=readMoveOperand_control_eq s state geometry thread O source v hsource
    simpa only [writeMemoryValue_pc,writeMemoryValue_instruction,writeMemoryValue_status,advance,scalarNextPC,scalarNextStatus]
      using And.intro (congrArg (·+1) hp) (And.intro (congrArg (·+1) hi) hs)
  case integerBinary op signed width dst a b=>
    split at h
    all_goals
      obtain ⟨av,_,h⟩:=control_bind_success _ _ _ h
      obtain ⟨ab,_,h⟩:=control_bind_success _ _ _ h
      obtain ⟨bv,_,h⟩:=control_bind_success _ _ _ h
      obtain ⟨bb,_,h⟩:=control_bind_success _ _ _ h
      obtain ⟨⟨result,state⟩,hchoose,h⟩:=control_bind_success _ _ _ h
      simp only [pure,Except.pure,Except.ok.injEq] at h
      subst next
      have frame:=chooseInteger_control_eq s.advance state O _ result hchoose
      simpa only [writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,writeMemoryValue_pc,
        writeMemoryValue_instruction,writeMemoryValue_status,write,advance,scalarNextPC,scalarNextStatus] using frame
  case select type dst a b predicate=>
    obtain ⟨av,_,h⟩:=control_bind_success _ _ _ h
    obtain ⟨checkedA,_,h⟩:=control_bind_success _ _ _ h
    obtain ⟨bv,_,h⟩:=control_bind_success _ _ _ h
    obtain ⟨checkedB,_,h⟩:=control_bind_success _ _ _ h
    obtain ⟨choice,_,h⟩:=control_bind_success _ _ _ h
    have frame:=writeInputValue_frame s.advance next _ type dst _ _ h
    exact ⟨frame.1,frame.2.1,frame.2.2.1⟩
  all_goals
    repeat' first
      | contradiction
      | fail_if_no_progress simp only [scalar_error_bind,scalar_throw] at h
      | obtain ⟨value,hvalue,h⟩:=control_bind_success _ _ _ h
      | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals simp [writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,write,advance,scalarNextPC,scalarNextStatus]

#print axioms chooseInteger_control_eq
#print axioms readMoveOperand_control_eq
#print axioms evalScalar_control_frame
end PTX.Model.MachineState
