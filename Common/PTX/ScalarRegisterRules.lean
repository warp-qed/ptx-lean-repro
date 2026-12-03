import Common.PTX.ScalarStateRules
import Common.PTX.RegisterAccess
namespace PTX.Model.MachineState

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
    have hd : r≠dst:=by simpa [ScalarOpcode.registerFootprint] using outside
    obtain ⟨⟨v,state⟩,hsource,h⟩:=register_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=register_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    have hr:=readMoveOperand_registers_eq s state geometry thread O source v hsource
    simpa [MachineState.write,MachineState.advance,PTX.put,hd] using congrArg (fun regs=>regs r) hr
  case integerConvert conversion dst source=>
    have hd : r≠dst:=by simpa [ScalarOpcode.registerFootprint] using outside
    obtain ⟨⟨v,state⟩,hsource,h⟩:=register_bind_success _ _ _ h
    obtain ⟨checked,_,h⟩:=register_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    have hr:=readMoveOperand_registers_eq s state geometry thread O source v hsource
    simpa [MachineState.write,MachineState.advance,PTX.put,hd] using congrArg (fun regs=>regs r) hr
  case integerBinary op signed width dst a b=>
    have hd : r≠dst:=by simpa [ScalarOpcode.registerFootprint] using outside
    obtain ⟨av,_,h⟩:=register_bind_success _ _ _ h
    obtain ⟨ab,_,h⟩:=register_bind_success _ _ _ h
    obtain ⟨bv,_,h⟩:=register_bind_success _ _ _ h
    obtain ⟨bb,_,h⟩:=register_bind_success _ _ _ h
    obtain ⟨⟨result,state⟩,hchoose,h⟩:=register_bind_success _ _ _ h
    simp only [pure,Except.pure,Except.ok.injEq] at h
    subst next
    have hr:=chooseInteger_registers_eq s.advance state O _ result hchoose
    simpa [MachineState.write,MachineState.advance,PTX.put,hd] using congrArg (fun regs=>regs r) hr
  case compare comparison type dst complement a b combine=>
    have hn : r≠dst ∧ r∉complement.toList := by
      simpa [ScalarOpcode.registerFootprint] using outside
    obtain ⟨av,_,h⟩:=register_bind_success _ _ _ h
    obtain ⟨bv,_,h⟩:=register_bind_success _ _ _ h
    cases type <;> cases combine
    all_goals repeat' obtain ⟨v,hv,h⟩:=register_bind_success _ _ _ h
    all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
    all_goals first
      | contradiction
      | solve |
        subst next
        cases complement with
        | none=>simp [MachineState.write,MachineState.advance,PTX.put,hn.1]
        | some other=>
          have ho : r≠other:=by simpa using hn.2
          simp [MachineState.write,MachineState.advance,PTX.put,hn.1,ho]
  all_goals repeat' obtain ⟨v,hv,h⟩:=register_bind_success _ _ _ h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals simp_all [ScalarOpcode.registerFootprint,MachineState.write,MachineState.advance,PTX.put]
#print axioms chooseInteger_registers_eq
#print axioms readMoveOperand_registers_eq
#print axioms evalScalar_register_frame
end PTX.Model.MachineState
