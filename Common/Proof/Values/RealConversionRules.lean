import Common.PTX.Semantics.RealConversion
namespace PTX.Model.MachineState
private theorem realCvt_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β) (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value:=by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

theorem evalRealConversion_provenance (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : RealConversionInstruction)
    (success : s.evalRealConversion geometry thread spec=.ok next) :
    realConversionForm spec=true ∧ ∃ (input : Scalar) (value : ℝ),
      s.operand geometry thread spec.source=.ok input ∧ real spec.sourceFormat input=.ok value ∧
      next=s.advance.write spec.dst (.real spec.destinationFormat value) := by
  unfold evalRealConversion at success
  split at success
  · rename_i supported
    obtain ⟨input,hin,success⟩:=realCvt_bind_success _ _ _ success
    obtain ⟨value,hvalue,success⟩:=realCvt_bind_success _ _ _ success
    cases success
    exact ⟨supported,input,value,hin,hvalue,rfl⟩
  · cases success

theorem evalRealConversion_control_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : RealConversionInstruction)
    (success : s.evalRealConversion geometry thread spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧ next.query=s.query ∧
      next.status=s.status ∧ next.events=s.events := by
  obtain ⟨_,input,value,_,_,rfl⟩:=evalRealConversion_provenance s next geometry thread spec success
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms evalRealConversion_provenance
#print axioms evalRealConversion_control_frame
end PTX.Model.MachineState
