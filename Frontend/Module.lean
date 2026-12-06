import Frontend.ModuleFeatures
import Frontend.MatrixContext
import Common.PTX.Admission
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
  let program←decodeFlatEntryBodyWithModel entry symbols model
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
    (header : PTXModuleHeader) (globals : List ExternSharedDecl)
    (abi : SourceEntryABI) (program : List Instruction)
    (header_ok : decodeModuleHeader sourceModule.directives=.ok header)
    (entries_ok : sourceModule.functions=[entry])
    (globals_ok : decodeModuleGlobals sourceModule.globals=.ok globals)
    (abi_ok : decodeSourceEntryABI header globals entry symbols=.ok abi)
    (features_ok : validateSourceBodyFeatures header entry.body=.ok ())
    (body_ok : decodeFlatEntryBodyWithModel entry symbols model=.ok program)
    (decoded_features_ok : program.forM (validateDecodedSourceFeatures header)=.ok ())
    (admitted : checkFoundationProgram program=.ok ()) :
    decodeSingleEntryModule sourceModule symbols model=
      .ok ⟨entry.name,header,abi,program,admitted⟩:=by
  simp only [decodeSingleEntryModule,header_ok,entries_ok,globals_ok,abi_ok,
    features_ok,body_ok,decoded_features_ok,bind,Except.bind,pure,Except.pure]
  split <;> simp_all

end PTX.Model.Source
