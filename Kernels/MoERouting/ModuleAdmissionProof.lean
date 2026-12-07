import Frontend.Module
import Kernels.MoERouting.Kernel
import Kernels.MoERouting.Ptx
namespace MoERouting
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace ModuleAdmission

def header : Source.PTXModuleHeader :=
  (Source.decodeModuleHeader Kernels.MoERouting.Source.module.directives).toOption.get (by decide)
def globals : List Source.StorageDecl :=
  (Source.decodeModuleGlobals Kernels.MoERouting.Source.module.globals).toOption.get (by decide)
def abi : Source.SourceEntryABI :=
  (Source.decodeSourceEntryABI header globals Kernels.MoERouting.Source.sourceFunction0 parameterSymbols).toOption.get (by decide)

theorem body_decoded : Source.decodeFlatEntryBodyWithModel
    Kernels.MoERouting.Source.sourceFunction0 parameterSymbols {}=.ok program:=by
  change Source.decodeFlatEntryBody Kernels.MoERouting.Source.sourceFunction0 parameterSymbols=.ok program
  rfl

theorem program_admission : checkFoundationProgram program=.ok ():=by rfl
noncomputable def checked : Source.CheckedSourceEntry :=
  ⟨Kernels.MoERouting.Source.sourceFunction0.name,header,abi,program,program_admission⟩

theorem module_decoded : Source.decodeSingleEntryModule Kernels.MoERouting.Source.module
    parameterSymbols=.ok checked:=by
  apply Source.decodeSingleEntryModule_of_checks
    (entry:=Kernels.MoERouting.Source.sourceFunction0) (globals:=globals)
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
end MoERouting
