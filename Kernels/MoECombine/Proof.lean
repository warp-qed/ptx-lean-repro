import Kernels.MoECombine.Kernel
namespace MoECombine
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem source_program :
    Source.decodeFlatEntryBody Kernels.MoECombine.Source.sourceFunction0 parameterSymbols=.ok program := rfl
theorem source_instruction_count : program.length=29 := rfl
theorem parameter_layout :
    (do
      let declarations←Source.parameterDeclarations Kernels.MoECombine.Source.sourceFunction0.header
      let layout←Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) : Source.M (List Source.AddressSymbol))=
      .ok parameterSymbols := rfl
theorem program_admitted : checkFoundationProgram program=.ok () := by decide
#print axioms source_program
#print axioms source_instruction_count
#print axioms parameter_layout
#print axioms program_admitted
end MoECombine
