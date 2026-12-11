import Frontend.Launch
import cutlass.Bug0050SparseSplitK.Kernel

namespace Cutlass.Bug0050SparseSplitK
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 400000

theorem buggy_source_program :
    Source.decodeFlatEntryBody BuggySource.sourceFunction0 buggyAddressSymbols = .ok buggyProgram := rfl

theorem fixed_source_program :
    Source.decodeFlatEntryBody FixedSource.sourceFunction0 fixedAddressSymbols = .ok fixedProgram := rfl

theorem buggy_program_admitted : checkFoundationProgram buggyProgram = .ok () := by decide
theorem fixed_program_admitted : checkFoundationProgram fixedProgram = .ok () := by decide

theorem geometry_valid : geometry.structuralValidity := by
  unfold LaunchGeometry.structuralValidity
  decide

theorem buggy_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    KernelAdmitted (buggyKernel p profile initial) := by
  refine ⟨geometry_valid, buggy_program_admitted, ?_⟩
  intro thread space address a b ha _
  simp [buggyKernel, memory, AddressModel.matchingWindows] at ha

theorem fixed_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    KernelAdmitted (fixedKernel p profile initial) := by
  refine ⟨geometry_valid, fixed_program_admitted, ?_⟩
  intro thread space address a b ha _
  simp [fixedKernel, memory, AddressModel.matchingWindows] at ha

def buggyHeader : Source.PTXModuleHeader :=
  (Source.decodeModuleHeader BuggySource.module.directives).toOption.get (by decide)
def buggyGlobals : List Source.StorageDecl :=
  (Source.decodeModuleGlobals BuggySource.module.globals).toOption.get (by decide)
def buggyABI : Source.SourceEntryABI :=
  (Source.decodeSourceEntryABI buggyHeader buggyGlobals BuggySource.sourceFunction0 buggyAddressSymbols).toOption.get (by decide)

def fixedHeader : Source.PTXModuleHeader :=
  (Source.decodeModuleHeader FixedSource.module.directives).toOption.get (by decide)
def fixedGlobals : List Source.StorageDecl :=
  (Source.decodeModuleGlobals FixedSource.module.globals).toOption.get (by decide)
def fixedABI : Source.SourceEntryABI :=
  (Source.decodeSourceEntryABI fixedHeader fixedGlobals FixedSource.sourceFunction0 fixedAddressSymbols).toOption.get (by decide)

def buggyChecked : Source.CheckedSourceEntry :=
  ⟨BuggySource.sourceFunction0.name, buggyHeader, buggyABI, buggyProgram, buggy_program_admitted⟩

def fixedChecked : Source.CheckedSourceEntry :=
  ⟨FixedSource.sourceFunction0.name, fixedHeader, fixedABI, fixedProgram, fixed_program_admitted⟩

theorem buggy_module_decoded :
    Source.decodeSingleEntryModule BuggySource.module buggyAddressSymbols {} = .ok buggyChecked := by
  apply Source.decodeSingleEntryModule_of_checks
    (entry := BuggySource.sourceFunction0) (globals := buggyGlobals)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact buggy_source_program
  · rfl
  · rfl

theorem fixed_module_decoded :
    Source.decodeSingleEntryModule FixedSource.module fixedAddressSymbols {} = .ok fixedChecked := by
  apply Source.decodeSingleEntryModule_of_checks
    (entry := FixedSource.sourceFunction0) (globals := fixedGlobals)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact fixed_source_program
  · rfl
  · rfl

theorem buggy_source_launch_decoded (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    Source.decodeSourceLaunch BuggySource.module buggyAddressSymbols {}
      geometry profile (memory p) initial = .ok (buggyKernel p profile initial) := by
  apply Source.decodeSourceLaunch_of_checks (source := buggyChecked)
  · exact buggy_module_decoded
  · exact geometry_valid
  · constructor
    · intro req h; cases h
    · intro max h; cases h; decide
  · rfl
  · rfl
  · rfl
  · rfl

theorem fixed_source_launch_decoded (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    Source.decodeSourceLaunch FixedSource.module fixedAddressSymbols {}
      geometry profile (memory p) initial = .ok (fixedKernel p profile initial) := by
  apply Source.decodeSourceLaunch_of_checks (source := fixedChecked)
  · exact fixed_module_decoded
  · exact geometry_valid
  · constructor
    · intro req h; cases h
    · intro max h; cases h; decide
  · rfl
  · rfl
  · rfl
  · rfl

end Cutlass.Bug0050SparseSplitK
