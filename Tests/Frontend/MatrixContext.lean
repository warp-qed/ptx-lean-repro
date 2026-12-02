import Frontend.MatrixContext

namespace PTX.Model.Tests.MatrixEntryModel
open Source
def entry : PTX.Syntax.Function :=
  ⟨"matrix_input",[".entry"],
    [.declaration [".reg",".b32","%r","<","4",">"],
     .declaration [".reg",".b64","%rd","<","1",">"],
     .instruction none "ldmatrix.sync.aligned.m8n8.x4.shared.b16"
       [.vector [.register "%r0",.register "%r1",.register "%r2",.register "%r3"],
        .address [.register "%rd0"]]]⟩

theorem missing_half_model_rejected :
    (decodeFlatEntryBodyWithModel entry [] {}).toOption=none := rfl

theorem explicit_half_model_preserved :
    (decodeFlatEntryBodyWithModel entry [] ⟨some .f16⟩).map
      (fun instructions=>instructions.map (fun instruction=>
        match instruction.opcode with
        | .ldMatrix spec=>some (spec.format,spec.count,spec.transpose,spec.space)
        | _=>none))=.ok [some (.f16,.four,false,.sharedCTA)] := rfl

#print axioms missing_half_model_rejected
#print axioms explicit_half_model_preserved
end PTX.Model.Tests.MatrixEntryModel
