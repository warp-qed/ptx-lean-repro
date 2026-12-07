import Kernels.HopperMatmulParam.Kernel
namespace HopperMatmulParam
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem source_program : Source.decodeFlatEntryBody
    Kernels.HopperMatmulParam.Source.sourceFunction0 parameterSymbols=.ok program:=rfl

theorem program_admitted : checkFoundationProgram program=.ok ():=by decide
noncomputable def checked : Source.CheckedSourceEntry:=
  ⟨Kernels.HopperMatmulParam.Source.sourceFunction0.name,sourceHeader,sourceABI,program,program_admitted⟩

theorem source_module : Source.decodeSingleEntryModule Kernels.HopperMatmulParam.Source.module
    parameterSymbols=.ok checked:=by
  apply Source.decodeSingleEntryModule_of_checks
    (entry:=Kernels.HopperMatmulParam.Source.sourceFunction0) (globals:=sourceGlobals)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change Source.decodeFlatEntryBody Kernels.HopperMatmulParam.Source.sourceFunction0 parameterSymbols=.ok program
    exact source_program
  · rfl
  · rfl

theorem source_instruction_count : program.length=68:=rfl
theorem parameter_image_bytes : sourceABI.layout.bytes=268:=by decide
end HopperMatmulParam
