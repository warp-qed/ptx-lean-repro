import Frontend.Launch
import cutlass.Bug0007CtaReduce.Kernel

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem real_zero_operand (env : Source.OperandEnvironment) :
    Source.realSourceOperand env .f32 (.literal "0f00000000") =
      .ok (.immediate (.real .f32 0)) := by
  have zero : Source.hexadecimalRealLiteral .f32 "0f00000000" = .ok (0 : ℚ) := by
    change Source.finiteBinaryLiteral 8 23 127 0 = .ok (0 : ℚ)
    norm_num [Source.finiteBinaryLiteral, pure, Except.pure, bind, Except.bind]
  simp [Source.realSourceOperand, zero, pure, Except.pure, bind, Except.bind]

theorem buggy_source_program :
    Source.decodeFlatEntryBody BuggySource.sourceFunction0 addressSymbols = .ok buggyProgram := by
  let env : Source.OperandEnvironment :=
    ⟨[⟨"%p".toList, 17, 1⟩, ⟨"%f".toList, 35, 32⟩,
      ⟨"%r".toList, 58, 32⟩, ⟨"%rd".toList, 17, 64⟩], addressSymbols⟩
  have hzero : Source.realSourceOperand env .f32 (.literal "0f00000000") =
      .ok (.immediate (.real .f32 0)) := real_zero_operand env
  change ((match Source.realSourceOperand env .f32 (.literal "0f00000000") with
    | .error reason => Except.error reason
    | .ok v0 =>
      match Source.realSourceOperand env .f32 (.literal "0f00000000") with
      | .error reason => Except.error reason
      | .ok v1 =>
        Except.ok ((buggyProgram.set 56
          ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 35 (.register 34) v0)⟩).set 101
          ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 51 (.register 50) v1)⟩)) :
      Source.M (List Instruction)) = Except.ok buggyProgram
  simp only [hzero]
  rfl

theorem fixed_source_program :
    Source.decodeFlatEntryBody FixedSource.sourceFunction0 addressSymbols = .ok fixedProgram := by
  let env : Source.OperandEnvironment :=
    ⟨[⟨"%p".toList, 17, 1⟩, ⟨"%f".toList, 35, 32⟩,
      ⟨"%r".toList, 62, 32⟩, ⟨"%rd".toList, 17, 64⟩], addressSymbols⟩
  have hzero : Source.realSourceOperand env .f32 (.literal "0f00000000") =
      .ok (.immediate (.real .f32 0)) := real_zero_operand env
  change ((match Source.realSourceOperand env .f32 (.literal "0f00000000") with
    | .error reason => Except.error reason
    | .ok v0 =>
      match Source.realSourceOperand env .f32 (.literal "0f00000000") with
      | .error reason => Except.error reason
      | .ok v1 =>
        Except.ok ((fixedProgram.set 57
          ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 35 (.register 34) v0)⟩).set 103
          ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 51 (.register 50) v1)⟩)) :
      Source.M (List Instruction)) = Except.ok fixedProgram
  simp only [hzero]
  rfl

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
    buggyABI.globals = buggyGlobals ++ [⟨scratchSymbol, 4, .sharedCTA, some 8, none⟩] := by decide

private theorem fixedABI_globals :
    fixedABI.globals = fixedGlobals ++ [⟨scratchSymbol, 4, .sharedCTA, some 8, none⟩] := by decide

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

private theorem validate_globals_with_scratch (p : Params) (gs : List Source.StorageDecl)
    (hunused : ∀ d ∈ gs, (addressSymbols.find? (fun s => s.name == d.name)).isNone = true) :
    Source.validateSourceStorageDeclarations
      (gs ++ [⟨scratchSymbol, 4, .sharedCTA, some 8, none⟩]) addressSymbols geometry (memory p) = .ok () := by
  unfold Source.validateSourceStorageDeclarations Source.validateSourceStorageDeclaration
  apply forM_ok
  intro decl hdecl
  simp only [List.mem_append, List.mem_singleton] at hdecl
  rcases hdecl with hgs | rfl
  · have hnone : addressSymbols.find? (fun s => s.name == decl.name) = none :=
      Option.isNone_iff_eq_none.mp (hunused decl hgs)
    cases decl.bytes <;> simp [hnone, pure, Except.pure]
  · have hfind : addressSymbols.find? (fun s => s.name == scratchSymbol) =
        some ⟨scratchSymbol, 32, 0⟩ := rfl
    simp only [hfind, Source.validateSourceStorageObject]
    have hw : (memory p).addressing.widths.forSpace .sharedCTA = .b32 := rfl
    rw [hw]
    have hcheck :
        (0 < (8 : Nat)) ∧
        ((⟨scratchSymbol, 32, 0⟩ : Source.AddressSymbol).value.toNat + 8 ≤ 2 ^ AddressWidth.b32.bits) ∧
        (0 < (4 : Nat) ∧ 4 &&& 3 = 0 ∧
          (⟨scratchSymbol, 32, 0⟩ : Source.AddressSymbol).value.toNat % 4 = 0) := by decide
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
    exact validate_globals_with_scratch p buggyGlobals buggyGlobals_unused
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
    exact validate_globals_with_scratch p fixedGlobals fixedGlobals_unused
  · rfl

#print axioms buggy_source_program
#print axioms fixed_source_program
#print axioms buggy_module_decoded
#print axioms fixed_module_decoded
#print axioms buggy_source_launch_decoded
#print axioms fixed_source_launch_decoded
end Cutlass.Bug0007CtaReduce
