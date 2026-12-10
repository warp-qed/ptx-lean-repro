import Common.Proof

namespace PTX.Model.Tests.CTABarrierAdmission
def previewResource : Operand:=.immediate (.bits 32 0)

theorem full_cta_form_admitted :
    foundationFullCTABarrierForm ⟨.sync,previewResource,none,true⟩=true := rfl
theorem dynamic_resource_form_admitted :
    foundationFullCTABarrierForm ⟨.sync,.register 4,none,false⟩=true := rfl
theorem explicit_count_form_admitted :
    foundationFullCTABarrierForm ⟨.sync,previewResource,some (.immediate (.bits 32 32)),true⟩=true := rfl
theorem zero_count_form_rejected :
    foundationFullCTABarrierForm ⟨.sync,previewResource,some (.immediate (.bits 32 0)),true⟩=false := rfl
theorem nonmultiple_count_form_rejected :
    foundationFullCTABarrierForm ⟨.sync,previewResource,some (.immediate (.bits 32 16)),true⟩=false := rfl
theorem full_cta_arrive_form_rejected :
    foundationFullCTABarrierForm ⟨.arrive,previewResource,none,true⟩=false := rfl
theorem malformed_resource_width_rejected :
    foundationFullCTABarrierForm ⟨.sync,.immediate (.bits 64 0),none,true⟩=false := rfl
theorem malformed_resource_value_rejected :
    foundationFullCTABarrierForm ⟨.sync,.immediate (.bits 32 16),none,true⟩=false := rfl

end PTX.Model.Tests.CTABarrierAdmission

namespace PTX.Model.Tests.CTABarrierAdmission
theorem whole_program_accepts_full_cta_sync :
    checkFoundationProgram [⟨none,.barrier ⟨.sync,previewResource,none,true⟩⟩,⟨none,.scalar .exit⟩]=.ok () := rfl
theorem whole_program_accepts_named_count_sync :
    checkFoundationProgram
      [⟨none,.barrier ⟨.sync,previewResource,some (.immediate (.bits 32 32)),true⟩⟩,
       ⟨none,.scalar .exit⟩]=.ok () := rfl
theorem unreachable_unsupported_count_rejected :
    checkFoundationProgram [⟨none,.scalar .exit⟩,
      ⟨none,.barrier ⟨.sync,previewResource,some (.immediate (.bits 32 16)),true⟩⟩]=
      .error ⟨1,"only supported full-CTA sync barrier forms are admitted"⟩ := rfl
end PTX.Model.Tests.CTABarrierAdmission
