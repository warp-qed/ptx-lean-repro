import Common.Proof.Execution.Collectives.WgmmaInputShapeRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
private theorem readSlot_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- Actual A-input events have precisely the evaluator's eight possible
input slots; register A emits none. This asserts no read value. -/
theorem readWgmmaA_slot_bound (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    ∀ event∈result.events,∃ slot,slot < 8 ∧
      event.origin=.asynchronous (geometry.threadId thread) s.instruction 0 slot := by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,readValues,success⟩:=readSlot_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=readSlot_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=readSlot_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=readSlot_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    obtain ⟨i,inRange,rfl⟩:=List.mem_map.mp member
    exact ⟨i.val,i.isLt,rfl⟩
#print axioms readWgmmaA_slot_bound
end PTX.Model.MachineState
