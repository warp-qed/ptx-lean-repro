import Frontend.Launch
import cutlass.Bug0024RmsNormOffset.Kernel

namespace Cutlass.Bug0024RmsNormOffset
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

private theorem real_half_operand (env : Source.OperandEnvironment) :
    Source.realSourceOperand env .f32 (.literal "0f3F000000") =
      .ok (.immediate (.real .f32 ((1 / 2 : ℚ) : ℝ))) := by
  have h : Source.hexadecimalRealLiteral .f32 "0f3F000000" = .ok (1 / 2 : ℚ) := by
    change Source.finiteBinaryLiteral 8 23 127 0x3F000000 = .ok (1 / 2 : ℚ)
    norm_num [Source.finiteBinaryLiteral, pure, Except.pure, bind, Except.bind]
  simp [Source.realSourceOperand, h, pure, Except.pure, bind, Except.bind]

private theorem real_one_operand (env : Source.OperandEnvironment) :
    Source.realSourceOperand env .f32 (.literal "0f3F800000") =
      .ok (.immediate (.real .f32 ((1 : ℚ) : ℝ))) := by
  have h : Source.hexadecimalRealLiteral .f32 "0f3F800000" = .ok (1 : ℚ) := by
    change Source.finiteBinaryLiteral 8 23 127 0x3F800000 = .ok (1 : ℚ)
    norm_num [Source.finiteBinaryLiteral, pure, Except.pure, bind, Except.bind]
  simp [Source.realSourceOperand, h, pure, Except.pure, bind, Except.bind]

theorem buggy_source_program :
    Source.decodeFlatEntryBody BuggySource.sourceFunction0 addressSymbols = .ok buggyProgram := by
  let env : Source.OperandEnvironment :=
    ⟨[⟨"%p".toList, 2, 1⟩, ⟨"%f".toList, 8, 32⟩,
      ⟨"%r".toList, 12, 32⟩, ⟨"%rd".toList, 11, 64⟩], addressSymbols⟩
  have hhalf := real_half_operand env
  have hone := real_one_operand env
  change ((match Source.realSourceOperand env .f32 (.literal "0f3F000000") with
    | .error reason => Except.error reason
    | .ok v0 =>
      match Source.realSourceOperand env .f32 (.literal "0f3F800000") with
      | .error reason => Except.error reason
      | .ok v1 =>
        Except.ok (buggyProgram.set 24
          ⟨none, .scalar (.realFma .f32 ⟨some .rn, .precise, false, false⟩ 7 (.register 6) v0 v1)⟩)) :
      Source.M (List Instruction)) = Except.ok buggyProgram
  simp only [hhalf, hone]
  rfl

theorem fixed_source_program :
    Source.decodeFlatEntryBody FixedSource.sourceFunction0 addressSymbols = .ok fixedProgram := by
  let env : Source.OperandEnvironment :=
    ⟨[⟨"%p".toList, 2, 1⟩, ⟨"%f".toList, 8, 32⟩,
      ⟨"%r".toList, 9, 32⟩, ⟨"%rd".toList, 13, 64⟩], addressSymbols⟩
  have hhalf := real_half_operand env
  have hone := real_one_operand env
  change ((match Source.realSourceOperand env .f32 (.literal "0f3F000000") with
    | .error reason => Except.error reason
    | .ok v0 =>
      match Source.realSourceOperand env .f32 (.literal "0f3F800000") with
      | .error reason => Except.error reason
      | .ok v1 =>
        Except.ok (fixedProgram.set 23
          ⟨none, .scalar (.realFma .f32 ⟨some .rn, .precise, false, false⟩ 7 (.register 6) v0 v1)⟩)) :
      Source.M (List Instruction)) = Except.ok fixedProgram
  simp only [hhalf, hone]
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
  · rfl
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
  · rfl
  · rfl

#print axioms buggy_source_launch_decoded
#print axioms fixed_source_launch_decoded

end Cutlass.Bug0024RmsNormOffset
