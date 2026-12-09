import Frontend.ModuleFeatures
import Frontend.MatrixContext
import Common.PTX.Syntax.Admission
namespace PTX.Model.Source

/-- A successful checked source entry retains source/header/ABI metadata and
an actual admission proof for its decoded program. This is not an ISA/hardware
faithfulness certificate: runtime layouts, pointer attributes, launch geometry
and mathematical abstractions still need their separate correspondence proofs. -/
structure CheckedSourceEntry where
  name : String
  header : PTXModuleHeader
  abi : SourceEntryABI
  program : List Instruction
  admitted : checkFoundationProgram program=.ok ()

/-- Target-dependent ldmatrix operand obligations are carried by the actual
instruction. A caller's symbolic half interpretation cannot override sm_75's
all-lane address requirement. No data values or ordering witnesses are inputs. -/
def sourceTargetProgram (header : PTXModuleHeader) (program : List Instruction) : List Instruction :=
  if header.target.sm ≤ 75 then
    program.map fun instruction => match instruction.opcode with
      | .ldMatrix spec => {instruction with opcode:=.ldMatrix {spec with checkAllLaneAddresses:=true}}
      | _ => instruction
  else program

theorem sourceTargetProgram_sm75_checked (header : PTXModuleHeader) (program : List Instruction)
    (target : header.target.sm≤75) (instruction : Instruction)
    (member : instruction ∈ sourceTargetProgram header program)
    (spec : LdMatrixInstruction) (kind : instruction.opcode=.ldMatrix spec) :
    spec.checkAllLaneAddresses=true := by
  simp only [sourceTargetProgram,ite_eq_left target,List.mem_map] at member
  obtain ⟨before,_,rfl⟩:=member
  cases opcode : before.opcode <;> simp_all
  rw [←kind]

/-- Whole-module decoding uses this target-aware body pass. Body-only decoding
still requires the caller to provide an explicit target correspondence. -/
noncomputable def decodeTargetedEntryBody (header : PTXModuleHeader) (entry : PTX.Syntax.Function)
    (symbols : List AddressSymbol) (model : SourceModelConfig) : M (List Instruction) := do
  let program←decodeFlatEntryBodyWithModel entry symbols model
  pure (sourceTargetProgram header program)

theorem decodeTargetedEntryBody_sm75_checked (header : PTXModuleHeader)
    (entry : PTX.Syntax.Function) (symbols : List AddressSymbol) (model : SourceModelConfig)
    (program : List Instruction) (decoded : decodeTargetedEntryBody header entry symbols model=.ok program)
    (target : header.target.sm≤75) (instruction : Instruction) (member : instruction∈program)
    (spec : LdMatrixInstruction) (kind : instruction.opcode=.ldMatrix spec) :
    spec.checkAllLaneAddresses=true := by
  unfold decodeTargetedEntryBody at decoded
  cases body : decodeFlatEntryBodyWithModel entry symbols model with
  | error error=>simp [body,bind,Except.bind] at decoded
  | ok original=>
    simp only [body,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at decoded
    subst program
    exact sourceTargetProgram_sm75_checked header original target instruction member spec kind

#print axioms sourceTargetProgram_sm75_checked
#print axioms decodeTargetedEntryBody_sm75_checked

/-- One explicit module-to-program entry for the connected flat-entry scope.
Every directive, storage declaration, header, relocation and source instruction
is checked. Multiple entries/device functions and unimplemented launch
attributes are explicit errors, never ignored by selecting a body. No payload,
ordinary Oracle answer, synchronization witness or Post is supplied here. -/
noncomputable def decodeSingleEntryModule (sourceModule : PTX.Syntax.Module)
    (symbols : List AddressSymbol) (model : SourceModelConfig := {}) : M CheckedSourceEntry:=do
  let header←decodeModuleHeader sourceModule.directives
  let [entry]:=sourceModule.functions | throw "single-entry source admission cannot ignore other entry/device functions"
  let globals←decodeModuleGlobals sourceModule.globals
  let abi←decodeSourceEntryABI header globals entry symbols
  validateSourceBodyFeatures header entry.body
  let program←decodeTargetedEntryBody header entry symbols model
  program.forM (validateDecodedSourceFeatures header)
  match admitted : checkFoundationProgram program with
  | .error failure=>throw s!"decoded instruction {failure.instruction} has no connected semantics: {failure.reason}"
  | .ok ()=>pure ⟨entry.name,header,abi,program,admitted⟩

/-- Compose independently checked source metadata and the existing exact
body-decoding proof. This avoids recomputing real literals while preserving
all header, ABI, feature and instruction-admission checks. -/
theorem decodeSingleEntryModule_of_checks
    (sourceModule : PTX.Syntax.Module) (symbols : List AddressSymbol)
    (model : SourceModelConfig) (entry : PTX.Syntax.Function)
    (header : PTXModuleHeader) (globals : List StorageDecl)
    (abi : SourceEntryABI) (program : List Instruction)
    (header_ok : decodeModuleHeader sourceModule.directives=.ok header)
    (entries_ok : sourceModule.functions=[entry])
    (globals_ok : decodeModuleGlobals sourceModule.globals=.ok globals)
    (abi_ok : decodeSourceEntryABI header globals entry symbols=.ok abi)
    (features_ok : validateSourceBodyFeatures header entry.body=.ok ())
    (body_ok : decodeFlatEntryBodyWithModel entry symbols model=.ok program)
    (target_program_ok : sourceTargetProgram header program=program)
    (decoded_features_ok : program.forM (validateDecodedSourceFeatures header)=.ok ())
    (admitted : checkFoundationProgram program=.ok ()) :
    decodeSingleEntryModule sourceModule symbols model=
      .ok ⟨entry.name,header,abi,program,admitted⟩:=by
  simp only [decodeSingleEntryModule,decodeTargetedEntryBody,header_ok,entries_ok,globals_ok,abi_ok,
    features_ok,body_ok,target_program_ok,decoded_features_ok,bind,Except.bind,pure,Except.pure]
  split <;> simp_all

end PTX.Model.Source
