import Common.Proof.Execution.Collectives.WgmmaDataRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem inputShape_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- The actual A-reader preserves register/shared storage form and emits no
program-agent events. In particular it cannot fabricate another issue. -/
theorem readWgmmaA_form (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs)
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    (match result.storage with
      | .registers fragments=>(List.finRange 4).map fragments
      | .shared ..=>[])=spec.fragmentRegisters ∧
    ∀ event∈result.events,event.programPoint=none := by
  cases form : spec.a with
  | registers fragments=>
    simp only [readWgmmaA,form] at success
    obtain ⟨values,readValues,success⟩:=inputShape_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    refine ⟨by simp only [WgmmaInstruction.fragmentRegisters,form],?_⟩
    intro event member
    cases member
  | shared descriptor transpose=>
    simp only [readWgmmaA,form] at success
    obtain ⟨operand,readOperand,success⟩:=inputShape_bind_success _ _ _ success
    obtain ⟨raw,readBits,success⟩:=inputShape_bind_success _ _ _ success
    obtain ⟨reads,readValues,success⟩:=inputShape_bind_success _ _ _ success
    simp only [pure,Except.pure,Except.ok.injEq] at success
    subst result
    refine ⟨by simp only [WgmmaInstruction.fragmentRegisters,form],?_⟩
    intro event member
    obtain ⟨i,member,rfl⟩:=List.mem_map.mp member
    rfl

theorem WgmmaData.fragment_registers {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (valid : data.Valid s next geometry thread environment oracle) :
    (data.record s).fragmentRegisters=spec.fragmentRegisters :=
  (readWgmmaA_form s geometry thread environment oracle spec data.a valid.aInputs).1

/-- New program-agent events from a successful issue are exactly the issue
record and async identity. Operand memory effects cannot inject other records. -/
theorem WgmmaData.program_events {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (valid : data.Valid s next geometry thread environment oracle)
    (event : Event SymbolicByte) (member : event∈next.events)
    (point : ProgramPoint) (origin : event.origin=.program point) :
    event∈s.events ∨ event=data.operation s geometry thread ∨ event=WgmmaData.issue s geometry thread := by
  have programHere : event.programPoint=some point := by
    simp [Event.programPoint,origin,EventOrigin.programPoint]
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | operation | issue) | aRead) | bRead
  · exact Or.inl old
  · exact Or.inr (Or.inl operation)
  · exact Or.inr (Or.inr issue)
  · have noProgram:=(readWgmmaA_form s geometry thread environment oracle spec data.a valid.aInputs).2
      event aRead
    rw [noProgram] at programHere
    cases programHere
  · obtain ⟨i,member,equal⟩:=List.mem_map.mp bRead
    subst event
    cases programHere

#print axioms readWgmmaA_form
#print axioms WgmmaData.fragment_registers
#print axioms WgmmaData.program_events
end PTX.Model.MachineState
