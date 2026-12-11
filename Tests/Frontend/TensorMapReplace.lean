import Frontend.Module

namespace Tests.Frontend.TensorMapReplace
open PTX.Model PTX.Model.Source

private def registers : OperandEnvironment := ⟨[⟨"%rd".toList,3,64⟩],[]⟩
private def arguments : List PTX.Syntax.Operand :=
  [.address [.register "%rd0"],.register "%rd1"]

example : (decodeTensorMapReplace registers
    "tensormap.replace.tile.global_address.global.b1024.b64" arguments).isOk=true := by decide
example : (decodeTensorMapReplace registers
    "tensormap.replace.tile.global_address.shared::cta.b1024.b64" arguments).isOk=true := by decide
example : (decodeTensorMapReplace registers
    "tensormap.replace.tile.global_address.b1024.b64" arguments).isOk=true := by decide
example : (decodeTensorMapReplace registers
    "tensormap.replace.tile.global_address.global.b1024.b32" arguments).isOk=false := by decide
example : (decodeTensorMapReplace registers
    "tensormap.replace.tile.global_dim.global.b1024.b64" arguments).isOk=false := by decide
example : (decodeTensorMapReplace registers
    "tensormap.replace.tile.global_address.shared::cluster.b1024.b64" arguments).isOk=false := by decide
example : (decodeTensorMapReplace registers
    "tensormap.replace.tile.global_address.global.b1024.b64.ignored" arguments).isOk=false := by decide

/-- Whole-entry checks exercise the real common decoder, feature validator
and unified admission together. This is source admission, not a runtime
UB-freedom or descriptor-publication certificate. -/
private def sourceModule (version target : String) : PTX.Syntax.Module :=
  ⟨"",[[".version",version],[".target",target],[".address_size","64"]],[],
    [⟨"replace_descriptor",[".entry","replace_descriptor","(",")"],
      [.declaration [".reg",".b64","%rd","<","3",">"],
       .instruction none "tensormap.replace.tile.global_address.global.b1024.b64" arguments,
       .instruction none "ret" []]⟩]⟩

private noncomputable def admittedSpaces (version target : String) : M (List AddressSpace) := do
  let entry←decodeSingleEntryModule (sourceModule version target) []
  pure (entry.program.filterMap fun instruction=>match instruction.opcode with
    | .tensorMapReplace spec=>some spec.space
    | _=>none)

theorem hopper_whole_entry_admitted : admittedSpaces "8.3" "sm_90a"=.ok [.global] := rfl

theorem old_version_whole_entry_rejected :
    (admittedSpaces "8.2" "sm_90a").toOption.isNone=true := rfl

theorem baseline_target_whole_entry_rejected :
    (admittedSpaces "8.3" "sm_90").toOption.isNone=true := rfl

#print axioms hopper_whole_entry_admitted
#print axioms old_version_whole_entry_rejected
#print axioms baseline_target_whole_entry_rejected

end Tests.Frontend.TensorMapReplace
