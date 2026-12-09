import Common.Proof.Execution.State.AddressConversionRules
import Common.PTX.Syntax.Admission

namespace PTX.Model.Tests.AddressConversion
def issuer : ThreadId:=⟨⟨⟨0,0,0⟩,0⟩,0,⟨0,by decide⟩⟩
def other : ThreadId:=⟨⟨⟨0,0,0⟩,1⟩,0,⟨0,by decide⟩⟩
def widths : AddressWidths:=⟨.b64,.b64,.b64,.b32,.b32,.b64⟩
def sharedWindow : AddressWindow:=
  ⟨.cta issuer.cta,.generic,16384,4096,by decide,by decide,.shared issuer.cta⟩
def localWindow : AddressWindow:=
  ⟨.thread issuer,.generic,32768,4096,by decide,by decide,.local issuer⟩
def constantWindow : AddressWindow:=
  ⟨.device 0,.generic,49152,4096,by decide,by decide,.constant 0⟩
def parameterWindow : AddressWindow:=
  ⟨.launch ⟨0,0⟩,.generic,65536,512,by decide,by decide,.kernelParam 0 0⟩
def model : AddressModel:=⟨widths,[sharedWindow,localWindow,constantWindow,parameterWindow]⟩

theorem shared_conversion_uses_window_base_in_both_directions :
    model.convertAddress issuer .toGeneric .sharedCTA 128=.ok 16512 ∧
    model.convertAddress issuer .fromGeneric .sharedCTA 16512=.ok 128 := by
  constructor <;> decide

theorem local_and_constant_conversion_preserve_their_namespace :
    model.convertAddress issuer .toGeneric .local 256=.ok 33024 ∧
    model.convertAddress issuer .fromGeneric .constant 49216=.ok 64 := by
  constructor <;> decide

theorem global_and_parameter_windows_remain_distinct :
    model.convertAddress issuer .toGeneric .global 65664=.ok 65664 ∧
    model.convertAddress issuer .fromGeneric .param 65664=.ok 128 := by
  constructor <;> decide

theorem foreign_CTA_does_not_use_another_CTA_window :
    (model.convertAddress other .fromGeneric .sharedCTA 16512).toOption=none := by decide

theorem generic_global_is_not_a_shared_address :
    (model.convertAddress issuer .fromGeneric .sharedCTA 8192).toOption=none := by decide

theorem unconnected_cluster_conversion_rejected_before_execution :
    (foundationOpcodeReason 1
      (.addressConversion ⟨.toGeneric,.sharedCluster,.b64,0,.register 1⟩)).isSome=true := rfl

theorem unified_address_conversion_does_not_depend_on_Oracle (s : MachineState)
    (g : LaunchGeometry) (t : ThreadCoord g) (p : MachineProfile)
    (env : MemoryEnvironment) (first second : Oracle)
    (spec : AddressConversionInstruction) :
    s.evalOpcode g t p env first (.addressConversion spec)=
      s.evalOpcode g t p env second (.addressConversion spec) := rfl

theorem generic_to_space_immediate_is_not_a_source_register :
    (foundationOpcodeReason 1
      (.addressConversion ⟨.fromGeneric,.global,.b64,0,.immediate (.bits 64 8192)⟩)).isSome=true := rfl

#print axioms generic_to_space_immediate_is_not_a_source_register
#print axioms shared_conversion_uses_window_base_in_both_directions
#print axioms local_and_constant_conversion_preserve_their_namespace
#print axioms global_and_parameter_windows_remain_distinct
#print axioms foreign_CTA_does_not_use_another_CTA_window
#print axioms generic_global_is_not_a_shared_address
#print axioms unconnected_cluster_conversion_rejected_before_execution
#print axioms unified_address_conversion_does_not_depend_on_Oracle
end PTX.Model.Tests.AddressConversion
