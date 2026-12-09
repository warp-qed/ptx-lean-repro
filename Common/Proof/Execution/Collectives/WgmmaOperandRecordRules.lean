import Common.Proof.Execution.Collectives.WgmmaInputShapeRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
private theorem operandRecord_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem readWgmmaA_shared_storage (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : WgmmaInstruction) (result : WgmmaAInputs) (register : Register)
    (transpose : Bool) (raw : BitVec 64) (form : spec.a=.shared register transpose)
    (registerValue : s.registers register=some (.bits 64 raw))
    (success : s.readWgmmaA geometry thread environment oracle spec=.ok result) :
    result.storage=.shared ⟨raw⟩ transpose := by
  simp only [readWgmmaA,form,operand,registerValue,bits,↓reduceDIte,pure,Except.pure,
    bind,Except.bind] at success
  obtain ⟨reads,values,success⟩:=operandRecord_bind_success _ _ _ success
  simp only [pure,Except.pure,Except.ok.injEq] at success
  subst result
  rfl

theorem WgmmaData.shared_a_storage {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (valid : data.Valid s next geometry thread environment oracle)
    (register : Register) (transpose : Bool) (raw : BitVec 64)
    (form : spec.a=.shared register transpose)
    (registerValue : s.registers register=some (.bits 64 raw)) :
    (data.record s).aStorage=.shared ⟨raw⟩ transpose :=
  readWgmmaA_shared_storage s geometry thread environment oracle spec data.a register transpose raw
    form registerValue valid.aInputs

theorem WgmmaData.b_descriptor {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (valid : data.Valid s next geometry thread environment oracle)
    (raw : BitVec 64) (registerValue : s.registers spec.b=some (.bits 64 raw)) :
    (data.record s).bDescriptor=⟨raw⟩ := by
  have operand:=valid.bRegister
  simp only [MachineState.operand,registerValue,Except.ok.injEq] at operand
  have rawEq:=valid.bBits
  rw [←operand] at rawEq
  simp only [bits,↓reduceDIte,Except.ok.injEq] at rawEq
  exact congrArg (fun word=>WgmmaDescriptor.mk word) rawEq.symm

#print axioms readWgmmaA_shared_storage
#print axioms WgmmaData.shared_a_storage
#print axioms WgmmaData.b_descriptor
end PTX.Model.MachineState
