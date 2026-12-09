import Common.Proof.Execution.Collectives.WgmmaInputShapeRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem readOnly_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- WGMMA A operands emit only memory reads, for both register and shared
operand forms. This says nothing about the values returned by those reads. -/
theorem readWgmmaA_no_writes (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    ∀ event∈result.events,∀ operation,event.memory?=some operation → operation.write=none := by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,readValues,success⟩:=readOnly_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member
    cases member
  | shared descriptorRegister transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=readOnly_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=readOnly_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=readOnly_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    intro event member operation memory
    obtain ⟨i,member,rfl⟩:=List.mem_map.mp member
    cases memory
    rfl

/-- A successful WGMMA cannot introduce any memory write. Its register
writeback remains unchanged; every memory write in the resulting event list
was already present in the input state. -/
theorem WgmmaData.new_write_in_previous {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (valid : data.Valid s next geometry thread environment oracle)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈next.events)
    (memory : event.memory?=some operation) (write : operation.write=some access) :
    event∈s.events := by
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | op | issue) | aRead) | bRead
  · exact old
  · subst event
    cases memory
  · subst event
    cases memory
  · have absent:=readWgmmaA_no_writes s geometry thread environment oracle spec data.a valid.aInputs
      event aRead operation memory
    rw [absent] at write
    cases write
  · obtain ⟨i,here,rfl⟩:=List.mem_map.mp bRead
    cases memory
    cases write

#print axioms readWgmmaA_no_writes
#print axioms WgmmaData.new_write_in_previous
end PTX.Model.MachineState
