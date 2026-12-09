import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.State.ScalarStateRules
import Common.PTX.Execution.RegisterAccess
namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem scalar_error_bind {α β : Type} (fault : MachineFault)
    (action : α → Except MachineFault β) :
    (Except.error fault >>= action)=.error fault := rfl
private theorem scalar_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl


private theorem register_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem chooseInteger_registers_eq (s next : MachineState) (O : Oracle)
    {width : Nat} (outcome : IntegerOutcome width) (value : BitVec width)
    (h : s.chooseInteger O outcome=.ok (value,next)) :
    next.registers=s.registers := by
  cases outcome with
  | value result=>
    simp only [chooseInteger,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    rfl
  | unspecified=>
    cases he : (readOracle O s.query >>= bits width) with
    | error fault=>simp [chooseInteger,he] at h
    | ok result=>
      simp only [chooseInteger,he,Except.ok.injEq,Prod.mk.injEq] at h
      cases h.2
      rfl

theorem readMoveOperand_registers_eq (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (O : Oracle) (operand : Operand) (value : Scalar)
    (h : s.readMoveOperand geometry thread O operand=.ok (value,next)) :
    next.registers=s.registers := by
  cases operand with
  | register register=>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩:=register_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    rfl
  | immediate immediate=>
    simp only [readMoveOperand] at h
    obtain ⟨v,_,h⟩:=register_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    cases h.2
    rfl
  | special register=>
    cases register
    all_goals simp only [readMoveOperand] at h
    all_goals obtain ⟨v,hv,h⟩:=register_bind_success _ _ _ h
    all_goals simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    all_goals cases h.2
    all_goals rfl


/-- Successful scalar execution changes only the destinations already listed
by the public register-use metadata. No kernel/register choice occurs here. -/
theorem evalScalar_register_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (O : Oracle) (opcode : ScalarOpcode)
    (r : Register) (outside : r∉opcode.registerFootprint.writes)
    (h : s.evalScalar geometry thread profile O opcode=.ok next) : next.registers r=s.registers r := by
  cases opcode <;> simp only [evalScalar] at h
  case move type dst source=>
    have different : r≠dst:=by simpa [ScalarOpcode.registerFootprint] using outside
    obtain ⟨⟨v,state⟩,hsource,h⟩:=register_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=register_bind_success _ _ _ h
    have frame:=writeInputValue_frame state.advance next source type dst checked _ h
    have previous:=readMoveOperand_registers_eq s state geometry thread O source v hsource
    exact (frame.2.2.2.2.2 r different).trans (congrArg (fun regs=>regs r) previous)
  case integerConvert conversion dst source=>
    have different : r≠dst:=by simpa [ScalarOpcode.registerFootprint] using outside
    obtain ⟨⟨v,state⟩,hsource,h⟩:=register_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=register_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    have previous:=readMoveOperand_registers_eq s state geometry thread O source v hsource
    simpa [writeMemoryValue_registers,advance,put,different] using congrArg (fun regs=>regs r) previous
  case integerBinary op signed width dst a b=>
    have different : r≠dst:=by simpa [ScalarOpcode.registerFootprint] using outside
    split at h
    all_goals
      obtain ⟨av,_,h⟩:=register_bind_success _ _ _ h
      obtain ⟨ab,_,h⟩:=register_bind_success _ _ _ h
      obtain ⟨bv,_,h⟩:=register_bind_success _ _ _ h
      obtain ⟨bb,_,h⟩:=register_bind_success _ _ _ h
      obtain ⟨⟨result,state⟩,hchoose,h⟩:=register_bind_success _ _ _ h
      simp only [pure,Except.pure,Except.ok.injEq] at h
      subst next
      have previous:=chooseInteger_registers_eq s.advance state O _ result hchoose
      simpa [writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,writeMemoryValue_registers,write,advance,put,different]
        using congrArg (fun regs=>regs r) previous
  case select type dst a b predicate=>
    have different : r≠dst:=by simpa [ScalarOpcode.registerFootprint] using outside
    obtain ⟨av,_,h⟩:=register_bind_success _ _ _ h
    obtain ⟨checkedA,_,h⟩:=register_bind_success _ _ _ h
    obtain ⟨bv,_,h⟩:=register_bind_success _ _ _ h
    obtain ⟨checkedB,_,h⟩:=register_bind_success _ _ _ h
    obtain ⟨choice,_,h⟩:=register_bind_success _ _ _ h
    have frame:=writeInputValue_frame s.advance next _ type dst _ _ h
    exact frame.2.2.2.2.2 r different
  all_goals
    repeat' first
      | contradiction
      | fail_if_no_progress simp only [scalar_error_bind,scalar_throw] at h
      | obtain ⟨value,hvalue,h⟩:=register_bind_success _ _ _ h
      | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals simp_all [ScalarOpcode.registerFootprint,writeInteger16,writeIntegerResult_pc,writeIntegerResult_instruction,writeIntegerResult_status,writeIntegerResult_events,writeIntegerResult_registers,
    writeMemoryValue_registers,write,advance,put]

#print axioms chooseInteger_registers_eq
#print axioms readMoveOperand_registers_eq
#print axioms evalScalar_register_frame
end PTX.Model.MachineState
