import Frontend.Launch
import Tests.Frontend.ConstantPointerSource

namespace PTX.Model.Tests.ConstantPointers
open PTX.Model Source

def parameter (space : Option AddressSpace) : ParameterDecl :=
  ⟨"pointer",".u64",64,1,false,8,some ⟨space,4⟩⟩

def conversion (direction : CvtaDirection) (space : AddressSpace) : Instruction :=
  ⟨none,.addressConversion ⟨direction,space,.b64,1,.register 0⟩⟩

theorem explicit_constant_buffer_and_forward_constant_conversion_rejected :
    validateSourceConstantPointerConversions [parameter (some .constant)]
      [conversion .toGeneric .constant] =
      .error "cvta.const is unsupported with constant-buffer pointer kernel parameters" := rfl

theorem constant_pointer_parameter_without_creation_is_not_this_restriction :
    validateSourceConstantPointerConversions [parameter (some .constant)]
      [⟨none,.scalar .exit⟩] = .ok () := rfl

theorem ordinary_global_pointer_does_not_trigger_constant_buffer_restriction :
    validateSourceConstantPointerConversions [parameter (some .global)]
      [conversion .toGeneric .constant] = .ok () := rfl

theorem unspecified_pointer_space_is_not_assumed_to_be_a_constant_buffer :
    validateSourceConstantPointerConversions [parameter none]
      [conversion .toGeneric .constant] = .ok () := rfl

theorem reverse_conversion_is_not_generic_pointer_creation :
    validateSourceConstantPointerConversions [parameter (some .constant)]
      [conversion .fromGeneric .constant] = .ok () := rfl

/-- The check scans the whole program rather than one selected execution. -/
theorem predicated_instruction_is_still_checked :
    validateSourceConstantPointerConversions [parameter (some .constant)]
      [{conversion .toGeneric .constant with guard:=some ⟨0,false⟩}] =
      .error "cvta.const is unsupported with constant-buffer pointer kernel parameters" := rfl

theorem actual_source_launch_rejects_unsupported_combination
    (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (initial : InitialMemory) :
    decodeSourceLaunch PTX.Tests.ConstantPointerSource.module [⟨"pointer",64,0⟩] {}
      geometry profile memory initial =
      .error "cvta.const is unsupported with constant-buffer pointer kernel parameters" := by
  rfl

#print axioms actual_source_launch_rejects_unsupported_combination
end PTX.Model.Tests.ConstantPointers
