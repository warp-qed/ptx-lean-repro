import Common.PTX.Semantics.CvtaParam
namespace PTX.Model.MachineState
private theorem cvtaData_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value:=by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩
private theorem cvtaData_error_bind {α β : Type} (fault : MachineFault) (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault:=rfl
private theorem cvtaData_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault:=rfl

/-- Invert the actual checked conversion, keeping the inverse ABI mapping.
No Oracle or assumed descriptor value is introduced. -/
theorem evalCvtaParam_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (spec : CvtaParamInstruction)
    (success : s.evalCvtaParam geometry thread environment spec=.ok next) :
    ∃ (value : Scalar) (raw : BitVec spec.width.bits)
      (converted : environment.addressing.ParameterGenericAddress (geometry.threadId thread)
        (AddressModel.directTarget (geometry.threadId thread) .param
          (environment.addressing.widths.paramWidth.truncate (raw.setWidth 64)))),
      s.operand geometry thread spec.source=.ok value ∧ bits spec.width.bits value=.ok raw ∧
      environment.addressing.parameterToGeneric (geometry.threadId thread) (raw.setWidth 64)=.ok converted ∧
      converted.address.toNat<2^spec.width.bits ∧
      next=s.advance.write spec.dst (.bits spec.width.bits (converted.address.setWidth spec.width.bits)):=by
  classical
  unfold evalCvtaParam at success
  obtain ⟨value,hvalue,success⟩:=cvtaData_bind_success _ _ _ success
  obtain ⟨raw,hraw,success⟩:=cvtaData_bind_success _ _ _ success
  cases conversion : environment.addressing.parameterToGeneric (geometry.threadId thread) (raw.setWidth 64) with
  | error reason=>simp [conversion,Except.mapError,cvtaData_error_bind] at success
  | ok converted=>
    simp only [conversion,Except.mapError,bind,Except.bind] at success
    split at success
    · rename_i fits
      cases success
      exact ⟨value,raw,converted,hvalue,hraw,conversion,fits,rfl⟩
    · simp only [cvtaData_throw,cvtaData_error_bind] at success
      cases success

theorem evalCvtaParam_control_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (spec : CvtaParamInstruction)
    (success : s.evalCvtaParam geometry thread environment spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧ next.query=s.query ∧
      next.status=s.status ∧ next.events=s.events:=by
  obtain ⟨value,raw,converted,_,_,_,_,rfl⟩:=evalCvtaParam_provenance s next geometry thread environment spec success
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
#print axioms evalCvtaParam_provenance
#print axioms evalCvtaParam_control_frame
end PTX.Model.MachineState
