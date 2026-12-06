import Frontend.Launch
namespace PTX.Model.Tests.SourceLaunch
open PTX.Model Source

theorem zero_grid_rejected : validateSourceLaunch {}
    ⟨⟨0,0⟩,⟨0,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩=
      .error "invalid structural launch geometry":=rfl

theorem reqntid_checks_dimensions : validateSourceLaunch ⟨some ⟨2,1,1⟩,none⟩
    ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨1,1,1⟩⟩=
      .error "launch disagrees with .reqntid":=rfl

theorem maxntid_checks_total : validateSourceLaunch ⟨none,some ⟨32,2,1⟩⟩
    ⟨⟨0,0⟩,⟨1,1,1⟩,⟨65,1,1⟩,⟨1,1,1⟩⟩=
      .error "launch exceeds .maxntid total":=rfl

theorem maxntid_accepts_equal_total_different_axes : validateSourceLaunch ⟨none,some ⟨32,2,1⟩⟩
    ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,64,1⟩,⟨1,1,1⟩⟩=.ok ():=rfl
def header : PTXModuleHeader:=⟨⟨9,4⟩,⟨"sm_90a",90,.architecture,⟨8,0⟩⟩,.b64,none⟩
theorem mismatched_global_width_rejected : validateSourceAddressWidths header
    ⟨.b64,.b32,.b64,.b32,.b32,.b64⟩=
      .error "source address_size disagrees with connected generic/global/parameter widths":=rfl
theorem state_specific_shared_width_retained : validateSourceAddressWidths header
    ⟨.b64,.b64,.b64,.b32,.b32,.b64⟩=.ok ():=rfl

theorem pointer_attribute_not_silently_ignored : validateSourcePointerAttributes
    [⟨"pointer",".u64",64,1,false,8,some ⟨some .global,16⟩⟩]=
      .error "runtime parameter pointer-attribute validation has not been connected":=rfl
end PTX.Model.Tests.SourceLaunch
