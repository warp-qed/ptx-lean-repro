import Kernels.HopperMatmul.Kernel
namespace HopperMatmul
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem source_decoded :
    Source.decodeFlatEntryBody Kernels.HopperMatmul.Source.sourceFunction0 parameterSymbols =
      .ok program := rfl
theorem source_instruction_count : program.length=68 := rfl
theorem parameter_layout :
    (do
      let declarations←Source.parameterDeclarations Kernels.HopperMatmul.Source.sourceFunction0.header
      let layout←Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) : Source.M (List Source.AddressSymbol))=
      .ok parameterSymbols := rfl
theorem source_admitted : checkFoundationProgram program = .ok () := by decide
#print axioms source_decoded
#print axioms source_admitted
end HopperMatmul
