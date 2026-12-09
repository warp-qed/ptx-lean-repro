import Common.Proof.Execution.Collectives.WgmmaInputShapeRules

namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem barrierEvent_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- A actual shared-input effect is a memory read; register inputs emit none.
This prevents an operand reader from fabricating barrier lifecycle records. -/
theorem readWgmmaA_memory_events (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread memory oracle spec=.ok result) :
    ∀ event∈result.events,∃ operation,event.kind=.memory operation := by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,readValues,success⟩:=barrierEvent_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=barrierEvent_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=barrierEvent_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=barrierEvent_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    exact ⟨_,rfl⟩

/-- Successful WGMMA issues introduce no mbarrier records, including on
asynchronous input agents. This is an event provenance fact, not a new
constraint on the evaluator or a statement about phase selection. -/
theorem WgmmaData.mbarrier_events {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle)
    (valid : data.Valid s next geometry thread memory oracle)
    (event : Event SymbolicByte) (member : event∈next.events)
    (record : MBarrierRecord) (kind : event.kind=.mbarrier record) :
    event∈s.events := by
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | operation | issue) | aRead) | bRead
  · exact old
  · subst event
    cases kind
  · subst event
    cases kind
  · obtain ⟨operation,form⟩:=readWgmmaA_memory_events s geometry thread memory oracle spec data.a
      valid.aInputs event aRead
    rw [form] at kind
    cases kind
  · obtain ⟨i,here,rfl⟩:=List.mem_map.mp bRead
    cases kind

#print axioms readWgmmaA_memory_events
#print axioms WgmmaData.mbarrier_events
end PTX.Model.MachineState
