import Common.Proof.Values.Integer16FrameRules
import Frontend.Memory
namespace PTX.Model.Tests.RealUnarySource
open Source
def env : OperandEnvironment :=
  ⟨[⟨"%f".toList,4,32⟩,⟨"%d".toList,4,64⟩],[]⟩

noncomputable def unaryView (opcode register : String) :
    M (RealUnary × FloatFormat × Option FloatRounding × FloatApproximation) := do
  let operation←decodeEntryOpcode env [] opcode [.register register,.register register]
  match operation with
  | .scalar (.realUnary op format mode _ _)=>pure (op,format,mode.rounding,mode.approximation)
  | _=>throw "floating unary opcode required"

theorem accepted_unary_forms_keep_qualifiers :
    ([("neg.f32","%f0"),("abs.f64","%d0"),("rcp.rz.f64","%d0"),
      ("rcp.approx.f32","%f0"),("sqrt.rp.f32","%f0"),("sqrt.approx.f32","%f0"),
      ("rsqrt.approx.f64","%d0"),("ex2.approx.f32","%f0"),("lg2.approx.f32","%f0")].mapM
        (fun pair=>unaryView pair.1 pair.2))=
      .ok [(.neg,.f32,none,.precise),(.abs,.f64,none,.precise),
        (.reciprocal,.f64,some .rz,.precise),(.reciprocal,.f32,none,.approx),
        (.sqrt,.f32,some .rp,.precise),(.sqrt,.f32,none,.approx),
        (.reciprocalSqrt,.f64,none,.approx),(.exp2,.f32,none,.approx),
        (.log2,.f32,none,.approx)] := rfl

theorem unsupported_unary_forms_rejected :
    (["rcp.f32","sqrt.f64","rsqrt.rn.f32","lg2.approx.f64",
      "neg.rn.f32","rcp.approx.ftz.f64","sqrt.approx.sat.f32"].map
        (fun name=>(unaryView name "%f0").toOption.isNone))=
      [true,true,true,true,true,true,true] := rfl

/-- Existing scalar execution applies the exact-real operation directly,
preserving the query cursor. No mathematical value comes from the Oracle. -/
theorem actual_unary_evaluation (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle)
    (operation : RealUnary) (mode : FloatMode) (destination : Register) (value : ℝ)
    (noSaturation : mode.saturate=false) :
    s.evalScalar geometry thread profile oracle
      (.realUnary operation .f32 mode destination (.immediate (.real .f32 value)))=
      .ok (s.advance.write destination (.real .f32 (realUnary operation value))) := by
  simp [bind,pure,Except.bind,Except.pure,MachineState.evalScalar,MachineState.operand,MachineState.real,
    MachineState.saturateReal,noSaturation]

#print axioms accepted_unary_forms_keep_qualifiers
#print axioms unsupported_unary_forms_rejected
#print axioms actual_unary_evaluation
end PTX.Model.Tests.RealUnarySource
