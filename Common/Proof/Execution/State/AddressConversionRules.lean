import Common.PTX.Semantics.AddressConversion
namespace PTX.Model.MachineState
private theorem cvta_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value:=by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩
private theorem cvta_error_bind {α β : Type} (fault : MachineFault) (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault:=rfl
private theorem cvta_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault:=rfl

theorem evalAddressConversion_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : AddressConversionInstruction)
    (success : s.evalAddressConversion geometry thread environment spec=.ok next) :
    ∃ (value : Scalar) (raw : BitVec spec.width.bits) (converted : BitVec 64),
      s.operand geometry thread spec.source=.ok value ∧ bits spec.width.bits value=.ok raw ∧
      environment.addressing.convertAddress (geometry.threadId thread) spec.direction spec.space
        (raw.setWidth 64)=.ok converted ∧
      converted.toNat<2^spec.width.bits ∧
      next=s.advance.write spec.dst (.bits spec.width.bits (converted.setWidth spec.width.bits)):=by
  classical
  unfold evalAddressConversion at success
  obtain ⟨value,hvalue,success⟩:=cvta_bind_success _ _ _ success
  obtain ⟨raw,hraw,success⟩:=cvta_bind_success _ _ _ success
  cases conversion : environment.addressing.convertAddress (geometry.threadId thread)
      spec.direction spec.space (raw.setWidth 64) with
  | error reason=>simp [conversion,Except.mapError,cvta_error_bind] at success
  | ok converted=>
    simp only [conversion,Except.mapError,bind,Except.bind] at success
    split at success
    · rename_i fits
      cases success
      exact ⟨value,raw,converted,hvalue,hraw,conversion,fits,rfl⟩
    · simp only [cvta_throw,cvta_error_bind] at success
      cases success

theorem evalAddressConversion_control_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : AddressConversionInstruction)
    (success : s.evalAddressConversion geometry thread environment spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧ next.query=s.query ∧
      next.status=s.status ∧ next.events=s.events:=by
  obtain ⟨value,raw,converted,_,_,_,_,rfl⟩:=
    evalAddressConversion_provenance s next geometry thread environment spec success
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms evalAddressConversion_provenance
#print axioms evalAddressConversion_control_frame
end PTX.Model.MachineState
