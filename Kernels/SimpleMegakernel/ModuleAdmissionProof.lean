import Frontend.Module
import Kernels.SimpleMegakernel.SourceProof
namespace SimpleMegakernel.Unified
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace ModuleAdmission

def header : Source.PTXModuleHeader :=
  (Source.decodeModuleHeader Kernels.SimpleMegakernel.Source.module.directives).toOption.get (by decide)
def globals : List Source.StorageDecl :=
  (Source.decodeModuleGlobals Kernels.SimpleMegakernel.Source.module.globals).toOption.get (by decide)
def abi : Source.SourceEntryABI :=
  (Source.decodeSourceEntryABI header globals Kernels.SimpleMegakernel.Source.sourceFunction0 parameterSymbols).toOption.get (by decide)

theorem body_decoded : Source.decodeFlatEntryBodyWithModel
    Kernels.SimpleMegakernel.Source.sourceFunction0 parameterSymbols {}=.ok program:=by
  change Source.decodeFlatEntryBody Kernels.SimpleMegakernel.Source.sourceFunction0 parameterSymbols=.ok program
  exact source_decodes_to_same_program

theorem program_admission : checkFoundationProgram program=.ok ():=by rfl
noncomputable def checked : Source.CheckedSourceEntry :=
  ⟨Kernels.SimpleMegakernel.Source.sourceFunction0.name,header,abi,program,program_admission⟩

theorem module_decoded : Source.decodeSingleEntryModule Kernels.SimpleMegakernel.Source.module
    parameterSymbols=.ok checked:=by
  apply Source.decodeSingleEntryModule_of_checks
    (entry:=Kernels.SimpleMegakernel.Source.sourceFunction0) (globals:=globals)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact body_decoded
  · rfl
  · rfl

theorem exact_program : checked.program=program:=rfl

theorem source_launch_compatible : abi.launch.compatible geometry:=by
  constructor
  · intro required found; cases found; rfl
  · intro maximum found; cases found
end ModuleAdmission
end SimpleMegakernel.Unified
