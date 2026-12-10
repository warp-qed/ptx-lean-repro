import Frontend

namespace PTX.Model.Tests.CTABarrierSource
open Source

theorem entry_dispatches_barrier :
    Source.decodeEntryOpcode ⟨[],[]⟩ [] "bar.sync" [.literal "0"]=
      .ok (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩) := rfl

def previewResource : Operand:=.immediate (.bits 32 0)
theorem bar_sync_alias :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "0"]=
      .ok (.barrier ⟨.sync,previewResource,none,true⟩) := rfl
theorem barrier_unaligned :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "barrier.cta.sync" [.literal "0"]=
      .ok (.barrier ⟨.sync,previewResource,none,false⟩) := rfl
theorem barrier_aligned :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "barrier.cta.sync.aligned" [.literal "0"]=
      .ok (.barrier ⟨.sync,previewResource,none,true⟩) := rfl
theorem named_count_admitted :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "0",.literal "32"]=
      .ok (.barrier ⟨.sync,previewResource,some (.immediate (.bits 32 32)),true⟩) := rfl
theorem named_count_nonmultiple_rejected :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "0",.literal "16"]=
      .error "CTA barrier count must be a positive multiple of 32" := rfl
theorem arrive_rejected :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.arrive" [.literal "0"]=
      .error "unsupported CTA barrier spelling; full-CTA sync only" := rfl
theorem resource_16_rejected :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "16"]=
      .error "CTA barrier resource must be in 0..15" := rfl
theorem resource_negative_rejected :
    decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "-1"]=
      .error "constant must fit unsigned 32 bits" := rfl

def barrierRegisterEnv : OperandEnvironment:=⟨[⟨"%r".toList,8,32⟩],[]⟩
theorem dynamic_resource_decoded :
    decodeFullCTABarrierOpcode barrierRegisterEnv "barrier.cta.sync" [.register "%r3"]=
      .ok (.barrier ⟨.sync,.register 3,none,false⟩) := rfl

#print axioms bar_sync_alias
#print axioms barrier_unaligned
#print axioms barrier_aligned
#print axioms named_count_admitted
#print axioms named_count_nonmultiple_rejected
#print axioms arrive_rejected
#print axioms resource_16_rejected
#print axioms resource_negative_rejected
#print axioms dynamic_resource_decoded
end PTX.Model.Tests.CTABarrierSource

namespace PTX.Model.Tests.CTABarrierFeatures
open Source

def sourceModule (version opcode : String) (afterExit : Bool := false) : PTX.Syntax.Module :=
  ⟨"",[[".version",version],[".target","sm_70"],[".address_size","64"]],[],
    [⟨"barrier_features",[".visible",".entry","barrier_features","(",")"],
      if afterExit then
        [.instruction none "ret" [],.instruction none opcode [.literal "0"]]
      else [.instruction none opcode [.literal "0"],.instruction none "ret" []]⟩]⟩

/-- The actual checked module entry enforces the spelling's version;
unqualified sync remains supported at the existing source baseline. -/
theorem whole_module_cta_qualifier_boundary :
    (decodeSingleEntryModule (sourceModule "7.7" "bar.cta.sync") []).toOption.isNone=true ∧
    (decodeSingleEntryModule (sourceModule "7.8" "bar.cta.sync") []).toOption.isSome=true ∧
    (decodeSingleEntryModule (sourceModule "7.7" "barrier.cta.sync") []).toOption.isNone=true ∧
    (decodeSingleEntryModule (sourceModule "7.8" "barrier.cta.sync") []).toOption.isSome=true ∧
    (decodeSingleEntryModule (sourceModule "6.0" "bar.sync") []).toOption.isSome=true ∧
    (decodeSingleEntryModule (sourceModule "6.0" "barrier.sync") []).toOption.isSome=true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unreachable_cta_qualifier_still_checked :
    (decodeSingleEntryModule (sourceModule "7.7" "bar.cta.sync" true) []).toOption.isNone=true := rfl

def featureHeader (version : PTXVersion) (sm : Nat) : PTXModuleHeader :=
  ⟨version,⟨"feature_check",sm,.baseline,⟨1,0⟩⟩,.b64,none⟩

/-- Instruction capability checks are separate from the connected whole
body's PTX6.0/sm70 floor;this does not add old-target module support. -/
theorem intrinsic_target_requirements :
    (validateSourceInstructionFeatures (featureHeader ⟨2,0⟩ 10) "bar.sync"
      [.literal "0",.literal "32"]).toOption.isNone=true ∧
    (validateSourceInstructionFeatures (featureHeader ⟨2,0⟩ 20) "bar.sync"
      [.literal "0",.literal "32"]).toOption.isSome=true ∧
    (validateSourceInstructionFeatures (featureHeader ⟨6,0⟩ 20) "barrier.sync"
      [.literal "0"]).toOption.isNone=true ∧
    (validateSourceInstructionFeatures (featureHeader ⟨6,0⟩ 30) "barrier.sync"
      [.literal "0"]).toOption.isSome=true := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms whole_module_cta_qualifier_boundary
#print axioms unreachable_cta_qualifier_still_checked
#print axioms intrinsic_target_requirements
end PTX.Model.Tests.CTABarrierFeatures
