import Frontend.Memory
import Frontend.Predicate
import Common.PTX.Syntax.Admission

namespace PTX.Model.Tests.PredicateSource
open Source
def env : OperandEnvironment:=
  ⟨[⟨"%r".toList,8,32⟩,⟨"%rd".toList,2,64⟩,⟨"%p".toList,4,1⟩],[]⟩

theorem ordered_real_compare_decoded :
    decodeSetpOpcode env "setp.ge.f32"
      [.register "%p0",.register "%r0",.register "%r1"]=
      .ok (.scalar (.compare .ge (.float .f32) 10 none (.register 0) (.register 1) none)) := rfl

theorem combined_compare_keeps_complement_and_negation :
    decodeSetpOpcode env "setp.gt.and.f32"
      [.pair [.register "%p0",.register "%p1"],.register "%r0",.register "%r1",
        .negate (.register "%p2")]=
      .ok (.scalar (.compare .gt (.float .f32) 10 (some 11) (.register 0) (.register 1)
        (some (.and,⟨12,true⟩)))) := rfl

theorem integer_combination_uses_same_backend :
    decodeSetpOpcode env "setp.eq.xor.u32"
      [.register "%p0",.register "%r0",.register "%r1",.register "%p2"]=
      .ok (.scalar (.compare .eq (.unsigned .w32) 10 none (.register 0) (.register 1)
        (some (.xor,⟨12,false⟩)))) := rfl

theorem real_selection_decoded :
    decodeSelpOpcode env "selp.f32"
      [.register "%r2",.register "%r0",.register "%r1",.register "%p0"]=
      .ok (.scalar (.select (.float .f32) 2 (.register 0) (.register 1) ⟨10,false⟩)) := rfl

theorem integer_selection_decoded :
    decodeSelpOpcode env "selp.u32"
      [.register "%r2",.register "%r0",.register "%r1",.negate (.register "%p0")]=
      .ok (.scalar (.select (.unsigned .w32) 2 (.register 0) (.register 1) ⟨10,true⟩)) := rfl

theorem entry_dispatches_predicate_forms :
    decodeEntryOpcode env [] "setp.ge.f32"
      [.register "%p0",.register "%r0",.register "%r1"]=
      decodeSetpOpcode env "setp.ge.f32"
        [.register "%p0",.register "%r0",.register "%r1"] ∧
    decodeEntryOpcode env [] "selp.f32"
      [.register "%r2",.register "%r0",.register "%r1",.register "%p0"]=
      decodeSelpOpcode env "selp.f32"
        [.register "%r2",.register "%r0",.register "%r1",.register "%p0"] := ⟨rfl,rfl⟩

theorem real_immediate_reaches_existing_literal_decoder :
    (decodeSetpOpcode env "setp.lt.f32"
      [.register "%p0",.register "%r0",.literal "0f00000000"]).toOption.isSome=true := by
  rfl

theorem unordered_and_ftz_forms_rejected :
    (decodeSetpOpcode env "setp.nan.f32"
      [.register "%p0",.register "%r0",.register "%r1"]).toOption=none ∧
    (decodeSetpOpcode env "setp.ge.ftz.f32"
      [.register "%p0",.register "%r0",.register "%r1",.register "%p2"]).toOption=none := ⟨rfl,rfl⟩

theorem mismatched_combination_arity_rejected :
    (decodeSetpOpcode env "setp.ge.and.f32"
      [.register "%p0",.register "%r0",.register "%r1"]).toOption=none ∧
    (decodeSetpOpcode env "setp.ge.f32"
      [.register "%p0",.register "%r0",.register "%r1",.register "%p2"]).toOption=none := ⟨rfl,rfl⟩

theorem raw_ordered_and_predicate_selection_rejected :
    (decodeSetpOpcode env "setp.lt.b32"
      [.register "%p0",.register "%r0",.register "%r1"]).toOption=none ∧
    (decodeSelpOpcode env "selp.pred"
      [.register "%p0",.register "%p1",.register "%p2",.register "%p3"]).toOption=none := ⟨rfl,rfl⟩

theorem real_predicate_program_admitted :
    checkFoundationProgram [
      ⟨none,.scalar (.compare .ge (.float .f32) 10 none (.register 0) (.register 1) none)⟩,
      ⟨none,.scalar (.select (.float .f32) 2 (.register 0) (.register 1) ⟨10,false⟩)⟩,
      ⟨none,.scalar (.compare .lt (.float .f64) 10 none (.register 8) (.register 9) none)⟩,
      ⟨none,.scalar (.select (.float .f64) 8 (.register 8) (.register 9) ⟨10,false⟩)⟩,
      ⟨none,.scalar .exit⟩]=.ok () := rfl

#print axioms ordered_real_compare_decoded
#print axioms combined_compare_keeps_complement_and_negation
#print axioms real_selection_decoded
#print axioms entry_dispatches_predicate_forms
#print axioms real_immediate_reaches_existing_literal_decoder
#print axioms real_predicate_program_admitted
end PTX.Model.Tests.PredicateSource
