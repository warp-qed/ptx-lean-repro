import Frontend.Module
namespace PTX.Model.Tests.ModuleAdmission
open PTX.Model Source

def rejected {α : Type} : M α → Bool
  | .error _=>true | .ok _=>false

def hopper : PTXModuleHeader:=
  (decodeModuleHeader [[".version","9.4"],[".target","sm_90a"],[".address_size","64"]]).toOption.get (by decide)
def baselineHopper : PTXModuleHeader:=
  (decodeModuleHeader [[".version","9.4"],[".target","sm_90"],[".address_size","64"]]).toOption.get (by decide)
def blackwell : PTXModuleHeader:=
  (decodeModuleHeader [[".version","9.4"],[".target","sm_100a"],[".address_size","64"]]).toOption.get (by decide)

theorem missing_header_rejected : rejected (decodeModuleHeader [])=true:=rfl
theorem duplicate_header_rejected : rejected (decodeModuleHeader
    [[".version","9.4"],[".target","sm_90a"],[".target","sm_90"],[".address_size","64"]])=true:=rfl
theorem future_version_rejected : rejected (decodePTXVersion "9.5")=true:=rfl
theorem unreleased_minor_version_rejected : rejected (decodePTXVersion "8.9")=true:=rfl
theorem renamed_target_rejected : rejected (decodePTXTarget ⟨9,4⟩ "sm_101a")=true:=rfl
theorem historical_target_spelling_accepted : (decodePTXTarget ⟨8,8⟩ "sm_101a").toOption.isSome=true:=by decide
/-- The pinned .target grammar lists sm_* names. A compiler-option virtual
architecture name is not silently treated as a PTX directive alias. -/
theorem compiler_virtual_target_name_rejected :
    rejected (decodePTXTarget ⟨9,4⟩ "compute_80")=true ∧
      rejected (decodeModuleHeader
        [[".version","9.4"],[".target","compute_90a"],[".address_size","64"]])=true := by
  constructor <;> rfl

theorem unknown_architecture_rejected : rejected (decodePTXTarget ⟨9,4⟩ "sm_95")=true:=rfl
theorem target_before_introduction_rejected : rejected (decodePTXTarget ⟨7,8⟩ "sm_90a")=true:=rfl
theorem semantic_target_option_rejected : rejected (decodeModuleHeader
    [[".version","9.4"],[".target","sm_90a",",","map_f64_to_f32"],[".address_size","64"]])=true:=rfl

/- These are source capability checks, not new asynchronous execution
fixtures or claims that an arbitrary opcode/operand list is decodable. -/
theorem wgmma_baseline_target_rejected :
    rejected (validateSourceInstructionFeatures baselineHopper "wgmma.fence.sync.aligned" [])=true:=rfl
theorem wgmma_future_architecture_rejected :
    rejected (validateSourceInstructionFeatures blackwell "wgmma.fence.sync.aligned" [])=true:=rfl
theorem wgmma_actual_architecture_feature :
    validateSourceInstructionFeatures hopper "wgmma.fence.sync.aligned" []=.ok ():=rfl
theorem explicit_tma_group_hopper_rejected : rejected
    (validateSourceInstructionFeatures hopper "cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes.cta_group::1" [])=true:=rfl

def entry : PTX.Syntax.Function:=
  ⟨"abi_fixture",[".entry","abi_fixture","(",".param",".u64","pointer",",",".param",".u32","count",")"],[]⟩
def validSymbols : List AddressSymbol:=[⟨"pointer",64,0⟩,⟨"count",64,8⟩]

theorem declared_parameter_layout_accepted :
    (decodeSourceEntryABI hopper [] entry validSymbols).toOption.isSome=true:=by decide
theorem overlapping_parameter_slots_rejected : rejected
    (decodeSourceEntryABI hopper [] entry [⟨"pointer",64,0⟩,⟨"count",64,4⟩])=true:=by decide
theorem unaligned_parameter_slot_rejected : rejected
    (decodeSourceEntryABI hopper [] entry [⟨"pointer",64,1⟩,⟨"count",64,12⟩])=true:=by decide
theorem missing_parameter_slot_rejected : rejected
    (decodeSourceEntryABI hopper [] entry [⟨"pointer",64,0⟩])=true:=by decide
theorem undeclared_relocation_rejected : rejected
    (decodeSourceEntryABI hopper [] entry (validSymbols++[⟨"invented",64,16⟩]))=true:=by decide
theorem wrong_address_width_rejected : rejected
    (decodeSourceEntryABI hopper [] entry [⟨"pointer",32,0⟩,⟨"count",64,8⟩])=true:=by decide
theorem unused_shared_declaration_accepted :
    (decodeSourceEntryABI hopper [⟨"dynamic",128,.sharedCTA,none,none⟩] entry validSymbols).toOption.isSome=true:=by decide
theorem unaligned_shared_binding_rejected : rejected
    (decodeSourceEntryABI hopper [⟨"dynamic",128,.sharedCTA,none,none⟩] entry (validSymbols++[⟨"dynamic",32,16⟩]))=true:=by decide

theorem maxntid_limits_total_not_axes :
    (SourceLaunchConstraints.mk none (some ⟨32,2,1⟩)).compatible
      ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,64,1⟩,⟨1,1,1⟩⟩:=by
  simp [SourceLaunchConstraints.compatible,Dim3.volume]
theorem reqntid_rejects_equal_volume_wrong_dimensions :
    ¬(SourceLaunchConstraints.mk (some ⟨2,1,1⟩) none).compatible
      ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨1,1,1⟩⟩:=by
  simp [SourceLaunchConstraints.compatible]

def cvtaEntry (source : PTX.Syntax.Operand) : PTX.Syntax.Function:=
  {entry with body:=[.declaration [".reg",".b64","%rd0"],
    .instruction none "cvta.param.u64" [.register "%rd0",source]]}

theorem actual_parameter_cvta_symbol_accepted :
    (decodeSourceEntryABI hopper [] (cvtaEntry (.symbol "pointer")) validSymbols).toOption.isSome=true:=by decide

theorem shared_symbol_cannot_masquerade_as_parameter : rejected
    (decodeSourceEntryABI hopper [⟨"dynamic",128,.sharedCTA,none,none⟩] (cvtaEntry (.symbol "dynamic"))
      (validSymbols++[⟨"dynamic",64,0⟩]))=true:=by decide

theorem literal_cannot_masquerade_as_source_address_symbol : rejected
    (decodeFlatEntryBody (cvtaEntry (.literal "0")) validSymbols)=true:=by decide
end PTX.Model.Tests.ModuleAdmission
