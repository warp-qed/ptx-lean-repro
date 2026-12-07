import Frontend.RuntimePointers
import Frontend.RuntimeStorage
import Frontend.ConstantPointers
namespace PTX.Model.Source

/-- Connected source launch constraints and common structural geometry only.
Physical target hardware limits and runtime pointer/layout correspondence
remain separate obligations; this check cannot certify those properties. -/
def validateSourceLaunch (constraints : SourceLaunchConstraints) (geometry : LaunchGeometry) : M Unit:=by
  letI : Decidable geometry.structuralValidity:=by
    unfold LaunchGeometry.structuralValidity
    infer_instance
  exact do
    unless geometry.structuralValidity do throw "invalid structural launch geometry"
    match constraints.requiredThreads with
    | none=>pure ()
    | some required=>unless geometry.blockDim=required do throw "launch disagrees with .reqntid"
    match constraints.maximumThreads with
    | none=>pure ()
    | some maximum=>unless geometry.blockDim.volume≤maximum.volume do throw "launch exceeds .maxntid total"

theorem validateSourceLaunch_ok_iff (constraints : SourceLaunchConstraints) (geometry : LaunchGeometry) :
    validateSourceLaunch constraints geometry=.ok () ↔
      geometry.structuralValidity ∧ constraints.compatible geometry:=by
  rcases constraints with ⟨required,maximum⟩
  cases required <;> cases maximum <;>
    simp [validateSourceLaunch,SourceLaunchConstraints.compatible,bind,Except.bind,pure,Except.pure,throw]
  all_goals split_ifs <;> simp_all

/-- The connected source-to-launch adapter uses the declared address size
for generic/global/entry-parameter addressing. Other environment profiles
need an explicit correspondence before they can enter through this API. -/
def validateSourceAddressWidths (header : PTXModuleHeader) (widths : AddressWidths) : M Unit:=do
  unless widths.genericWidth=header.addressWidth ∧ widths.globalWidth=header.addressWidth ∧
      widths.paramWidth=header.addressWidth do
    throw "source address_size disagrees with connected generic/global/parameter widths"
  pure ()

/-- Build the actual common launch FROM the checked source program, retaining
its supplied geometry, profile, address environment, immutable host parameter
image and initial bytes. No oracle, expected result or Pre/Post is an input.
The resulting launch still requires ordinary KernelAdmitted/Consistent and
runtime-layout correspondence; source checks never replace memory protocols. -/
noncomputable def decodeSourceLaunch (sourceModule : PTX.Syntax.Module)
    (symbols : List AddressSymbol) (model : SourceModelConfig)
    (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (initial : InitialMemory) : M KernelLaunch:=do
  let source←decodeSingleEntryModule sourceModule symbols model
  validateSourceConstantPointerConversions source.abi.parameters source.program
  validateSourceLaunch source.abi.launch geometry
  validateSourceAddressWidths source.header memory.addressing.widths
  validateSourcePointerAttributes source.abi.layout geometry memory
  validateSourceStorageDeclarations source.abi.globals symbols geometry memory
  pure ⟨source.program,geometry,profile,memory,initial⟩

theorem decodeSourceLaunch_of_checks (sourceModule : PTX.Syntax.Module)
    (symbols : List AddressSymbol) (model : SourceModelConfig)
    (source : CheckedSourceEntry) (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (initial : InitialMemory)
    (decoded : decodeSingleEntryModule sourceModule symbols model=.ok source)
    (geometry_ok : geometry.structuralValidity)
    (launch_ok : source.abi.launch.compatible geometry)
    (widths_ok : validateSourceAddressWidths source.header memory.addressing.widths=.ok ())
    (pointer_attributes_ok : validateSourcePointerAttributes source.abi.layout geometry memory=.ok ())
    (storage_ok : validateSourceStorageDeclarations source.abi.globals symbols geometry memory=.ok ())
    (constant_pointers_ok : validateSourceConstantPointerConversions source.abi.parameters source.program=.ok ()) :
    decodeSourceLaunch sourceModule symbols model geometry profile memory initial=
      .ok ⟨source.program,geometry,profile,memory,initial⟩:=by
  have checked:= (validateSourceLaunch_ok_iff source.abi.launch geometry).mpr ⟨geometry_ok,launch_ok⟩
  simp only [decodeSourceLaunch,decoded,checked,widths_ok,pointer_attributes_ok,storage_ok,constant_pointers_ok,bind,Except.bind,pure,Except.pure]
end PTX.Model.Source
