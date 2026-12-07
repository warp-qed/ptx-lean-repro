import Frontend.Module
import Kernels.AmpereTiledMatmul.SourceProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace ModuleAdmission

def header : Source.PTXModuleHeader :=
  (Source.decodeModuleHeader Kernels.AmpereTiledMatmul.Source.module.directives).toOption.get (by decide)
def globals : List Source.StorageDecl :=
  (Source.decodeModuleGlobals Kernels.AmpereTiledMatmul.Source.module.globals).toOption.get (by decide)
def abi : Source.SourceEntryABI :=
  (Source.decodeSourceEntryABI header globals Kernels.AmpereTiledMatmul.Source.sourceFunction0 parameterSymbols).toOption.get (by decide)

theorem body_decoded : Source.decodeFlatEntryBodyWithModel
    Kernels.AmpereTiledMatmul.Source.sourceFunction0 parameterSymbols ⟨some .f16⟩=.ok program:=by
  exact source_program

theorem program_admission : checkFoundationProgram program=.ok ():=by rfl
noncomputable def checked : Source.CheckedSourceEntry :=
  ⟨Kernels.AmpereTiledMatmul.Source.sourceFunction0.name,header,abi,program,program_admission⟩

theorem module_decoded : Source.decodeSingleEntryModule Kernels.AmpereTiledMatmul.Source.module
    parameterSymbols ⟨some .f16⟩=.ok checked:=by
  apply Source.decodeSingleEntryModule_of_checks
    (entry:=Kernels.AmpereTiledMatmul.Source.sourceFunction0) (globals:=globals)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact body_decoded
  · rfl
  · rfl

theorem exact_program : checked.program=program:=rfl

theorem source_launch_compatible (p : Params) : abi.launch.compatible (geometry p):=by
  exact Source.source_launch_unrestricted (geometry p)
end ModuleAdmission
end AmpereTiledMatmul
