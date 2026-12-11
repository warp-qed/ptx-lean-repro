import Frontend.Launch
import cutlass.Bug0001CpAsyncScale.Kernel

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model

set_option maxHeartbeats 800000

theorem buggy_source_program :
    Source.decodeFlatEntryBody BuggySource.sourceFunction0 addressSymbols = .ok buggyProgram :=
  rfl

theorem fixed_source_program :
    Source.decodeFlatEntryBody FixedSource.sourceFunction0 addressSymbols = .ok fixedProgram :=
  rfl

theorem buggy_program_admitted : checkFoundationProgram buggyProgram = .ok () := by decide
theorem fixed_program_admitted : checkFoundationProgram fixedProgram = .ok () := by decide

theorem geometry_valid : geometry.structuralValidity := by
  unfold LaunchGeometry.structuralValidity
  decide

theorem buggy_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    KernelAdmitted (buggyKernel p profile initial) := by
  refine ⟨geometry_valid, buggy_program_admitted, ?_⟩
  intro th space address a b ha _
  simp [buggyKernel, memory, AddressModel.matchingWindows] at ha

theorem fixed_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    KernelAdmitted (fixedKernel p profile initial) := by
  refine ⟨geometry_valid, fixed_program_admitted, ?_⟩
  intro th space address a b ha _
  simp [fixedKernel, memory, AddressModel.matchingWindows] at ha

def buggyHeader : Source.PTXModuleHeader :=
  (Source.decodeModuleHeader BuggySource.module.directives).toOption.get (by decide)
def buggyGlobals : List Source.StorageDecl :=
  (Source.decodeModuleGlobals BuggySource.module.globals).toOption.get (by decide)
def buggyABI : Source.SourceEntryABI :=
  (Source.decodeSourceEntryABI buggyHeader buggyGlobals BuggySource.sourceFunction0 addressSymbols).toOption.get (by decide)

def fixedHeader : Source.PTXModuleHeader :=
  (Source.decodeModuleHeader FixedSource.module.directives).toOption.get (by decide)
def fixedGlobals : List Source.StorageDecl :=
  (Source.decodeModuleGlobals FixedSource.module.globals).toOption.get (by decide)
def fixedABI : Source.SourceEntryABI :=
  (Source.decodeSourceEntryABI fixedHeader fixedGlobals FixedSource.sourceFunction0 addressSymbols).toOption.get (by decide)

noncomputable def buggyChecked : Source.CheckedSourceEntry :=
  ⟨BuggySource.sourceFunction0.name, buggyHeader, buggyABI, buggyProgram, buggy_program_admitted⟩

noncomputable def fixedChecked : Source.CheckedSourceEntry :=
  ⟨FixedSource.sourceFunction0.name, fixedHeader, fixedABI, fixedProgram, fixed_program_admitted⟩

theorem buggy_module_decoded :
    Source.decodeSingleEntryModule BuggySource.module addressSymbols {} = .ok buggyChecked := by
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
    Source.decodeSingleEntryModule FixedSource.module addressSymbols {} = .ok fixedChecked := by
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

private theorem buggyABI_globals :
    buggyABI.globals = buggyGlobals ++ [⟨smemSymbol, 4, .sharedCTA, some 16, none⟩] := by decide

private theorem fixedABI_globals :
    fixedABI.globals = fixedGlobals ++ [⟨smemSymbol, 4, .sharedCTA, some 16, none⟩] := by decide

private theorem buggyGlobals_unused :
    ∀ d ∈ buggyGlobals, (addressSymbols.find? (fun s => s.name == d.name)).isNone = true := by decide

private theorem fixedGlobals_unused :
    ∀ d ∈ fixedGlobals, (addressSymbols.find? (fun s => s.name == d.name)).isNone = true := by decide

private theorem threads_cta0 :
    ∀ th ∈ geometry.threads, th.cta = cta0 := by decide

private theorem forM_ok {α : Type} (l : List α) (f : α → Source.M Unit)
    (h : ∀ x ∈ l, f x = .ok ()) : l.forM f = .ok () := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.forM, h a (by simp), bind, Except.bind,
      ih (fun x hx => h x (by simp [hx]))]

private theorem validate_globals_with_smem (p : Params) (gs : List Source.StorageDecl)
    (hunused : ∀ d ∈ gs, (addressSymbols.find? (fun s => s.name == d.name)).isNone = true) :
    Source.validateSourceStorageDeclarations
      (gs ++ [⟨smemSymbol, 4, .sharedCTA, some 16, none⟩]) addressSymbols geometry (memory p) = .ok () := by
  unfold Source.validateSourceStorageDeclarations Source.validateSourceStorageDeclaration
  apply forM_ok
  intro decl hdecl
  simp only [List.mem_append, List.mem_singleton] at hdecl
  rcases hdecl with hgs | rfl
  · have hnone : addressSymbols.find? (fun s => s.name == decl.name) = none :=
      Option.isNone_iff_eq_none.mp (hunused decl hgs)
    cases decl.bytes <;> simp [hnone, pure, Except.pure]
  · have hfind : addressSymbols.find? (fun s => s.name == smemSymbol) =
        some ⟨smemSymbol, 32, 0⟩ := rfl
    simp only [hfind, Source.validateSourceStorageObject]
    have hw : (memory p).addressing.widths.forSpace .sharedCTA = .b32 := rfl
    rw [hw]
    have hcheck :
        (0 < (16 : Nat)) ∧
        ((⟨smemSymbol, 32, 0⟩ : Source.AddressSymbol).value.toNat + 16 ≤ 2 ^ AddressWidth.b32.bits) ∧
        (0 < (4 : Nat) ∧ 4 &&& 3 = 0 ∧
          (⟨smemSymbol, 32, 0⟩ : Source.AddressSymbol).value.toNat % 4 = 0) := by decide
    simp only [hcheck, and_self, ite_true, bind, Except.bind]
    apply forM_ok
    intro th hth
    have hcta := threads_cta0 th hth
    simp only [Source.storageOwnerSpace, hcta, pure, Except.pure]
    apply forM_ok
    intro off hoff
    simp only [List.mem_range] at hoff
    have hoff_toNat : (BitVec.ofNat 64 off).toNat = off := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hres : (memory p).addressing.resolve th .sharedCTA (BitVec.ofNat 64 off) =
        some ⟨.shared cta0, BitVec.ofNat 64 off⟩ := by
      simp [AddressModel.resolve, AddressModel.directTarget, AddressWidths.forSpace, memory, hcta,
        AddressWidth.truncate, AddressWidth.bits]
      exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    have hlay : ((memory p).layout ⟨.shared cta0, BitVec.ofNat 64 off⟩).isSome = true := by
      simp [memory, hoff_toNat, hoff]
    simp [hres, hlay]

theorem buggy_source_launch_decoded (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    Source.decodeSourceLaunch BuggySource.module addressSymbols {}
      geometry profile (memory p) initial = .ok (buggyKernel p profile initial) := by
  apply Source.decodeSourceLaunch_of_checks (source := buggyChecked)
  · exact buggy_module_decoded
  · exact geometry_valid
  · constructor
    · intro req h; cases h
    · intro max h; cases h; decide
  · rfl
  · rfl
  · simp only [buggyChecked, buggyABI_globals]
    exact validate_globals_with_smem p buggyGlobals buggyGlobals_unused
  · rfl

theorem fixed_source_launch_decoded (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    Source.decodeSourceLaunch FixedSource.module addressSymbols {}
      geometry profile (memory p) initial = .ok (fixedKernel p profile initial) := by
  apply Source.decodeSourceLaunch_of_checks (source := fixedChecked)
  · exact fixed_module_decoded
  · exact geometry_valid
  · constructor
    · intro req h; cases h
    · intro max h; cases h; decide
  · rfl
  · rfl
  · simp only [fixedChecked, fixedABI_globals]
    exact validate_globals_with_smem p fixedGlobals fixedGlobals_unused
  · rfl

#print axioms buggy_source_launch_decoded
#print axioms fixed_source_launch_decoded

end Cutlass.Bug0001CpAsyncScale
