import Frontend.ModuleABI
namespace PTX.Model.Source

/-- Check a source feature against its declared PTX version and baseline
architecture capability. Architecture-specific WGMMA is checked separately. -/
def requireSourceFeature (header : PTXModuleHeader) (version sm : Nat) (feature : String) : M Unit:=do
  unless version≤header.version.rank do throw s!"{feature} requires a newer PTX version"
  unless sm≤header.target.sm do throw s!"{feature} is unavailable for this target architecture"
  pure ()

def PTXTarget.familyNumber (target : PTXTarget) : Nat:=
  if target.sm=101 then 11 else target.sm/10

def PTXTarget.supportsBlackwell10x11xFamily (target : PTXTarget) : Bool:=
  target.kind != .baseline && (target.familyNumber==10 || target.familyNumber==11)

/-- Architecture capabilities are not ordered by SM number. The initial
source bridge represents the paper's Hopper sm_90a target explicitly; later
architecture/family forms must be connected without enabling plain sm_90.
This declared boundary does not change the generic backend's data semantics. -/
def validateTensorMapReplaceHeader (header : PTXModuleHeader) : M Unit:=do
  unless 83≤header.version.rank do throw "tensormap.replace requires PTX8.3 or later"
  unless header.target.sm=90 ∧ header.target.kind=.architecture do
    throw "connected tensormap.replace source bridge requires sm_90a"
  pure ()


/-- Feature checks for forms accepted by the connected source decoders.
The current scoped-memory source interface begins at PTX6.0/sm70; older
legacy memory semantics are not silently asserted equivalent. Unsupported
instructions/qualifiers still fail in the actual body decoder afterward. -/
def validateSourceInstructionFeatures (header : PTXModuleHeader) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Unit:=do
  let tokens:=opcodeTokens opcode
  if tokens.contains "shared::cta" then requireSourceFeature header 78 30 "shared::cta qualifier"
  if tokens.contains "shared::cluster" || tokens.contains "cluster" then
    requireSourceFeature header 78 90 "cluster qualifier"
  if tokens.contains "f64" then requireSourceFeature header 12 13 "f64 instructions"
  match tokens with
  | "ld"::rest | "st"::rest=>
      if rest.contains "param::entry" || rest.contains "param::func" then
        requireSourceFeature header 83 70 "explicit parameter space sub-qualifier"
      if rest.contains "volatile" && rest.contains "local" then
        requireSourceFeature header 91 70 "volatile local memory"
      if rest.contains "v8" ||
          (rest.contains "v4" && (rest.getLast?==some "b64" ||
            rest.getLast?==some "u64" || rest.getLast?==some "s64" ||
            rest.getLast?==some "f64")) then
        requireSourceFeature header 88 100 "32-byte ordinary vector memory"
  | "cvta"::rest=>
      if rest.contains "param" || rest.contains "param::entry" then
        requireSourceFeature header 77 70 "cvta.param"
      if rest.contains "const" then requireSourceFeature header 31 20 "cvta.const"
      if rest.contains "param::entry" then requireSourceFeature header 83 70 "explicit cvta.param::entry"
  | "tensormap"::"replace"::_=>validateTensorMapReplaceHeader header
  | "wgmma"::_=>
      requireSourceFeature header 80 90 "WGMMA"
      unless header.target.sm=90 ∧ header.target.kind=.architecture do
        throw "WGMMA requires the architecture-specific sm_90a target"
  | "mma"::_=>requireSourceFeature header 70 80 "supported m16n8k16 MMA"
  | "ldmatrix"::_=>requireSourceFeature header 65 75 "supported m8n8.b16 ldmatrix"
  | "shfl"::_=>requireSourceFeature header 60 30 "shfl.sync"
  | "bar"::rest=>
      requireSourceFeature header 10 10 "bar.sync"
      if rest.contains "cta" then
        requireSourceFeature header 78 10 "CTA barrier .cta qualifier"
      if decide (operands.length≥2) ||
          (match operands.head? with
            | some (.register _) | some (.symbol _)=>true
            | _=>false) then
        requireSourceFeature header 20 20 "CTA barrier register/count operands"
  | "barrier"::rest=>
      requireSourceFeature header 60 30 "barrier instruction"
      if rest.contains "cta" then
        requireSourceFeature header 78 30 "CTA barrier .cta qualifier"
  | "cp"::"async"::"bulk"::rest=>
      requireSourceFeature header 80 90 "bulk asynchronous copies"
      if rest.head?=some "tensor" then
        if tokens.contains "shared::cta" then
          requireSourceFeature header 86 90 "TMA shared::cta destination"
        if tokens.contains "cta_group::1" || tokens.contains "cta_group::2" then
          requireSourceFeature header 86 100 "explicit TMA cta_group qualifier"
          unless header.target.supportsBlackwell10x11xFamily do
            throw "explicit TMA cta_group needs a supported 10x/11x family or architecture-specific target"
      else
        -- Only a destination shared::cta introduces the PTX8.6 form; a
        -- source shared::cta was already present in the PTX8.0 routes.
        if rest.head?=some "shared::cta" then
          requireSourceFeature header 86 90 "bulk shared::cta destination"
        if tokens.contains "weak" || tokens.contains "relaxed" || tokens.contains "b128" then
          requireSourceFeature header 93 90 "explicit bulk semantics/scope/type"
          unless (header.target.sm==90 && header.target.kind==.architecture) ||
              header.target.supportsBlackwell10x11xFamily do
            throw "explicit bulk semantics/scope/type requires sm_90a or supported 10x/11x family capabilities"
  | "cp"::"async"::_=>
      requireSourceFeature header 70 80 "ordinary cp.async and its controls"
  | "mbarrier"::operation::_=>
      requireSourceFeature header 70 80 "mbarrier"
      if tokens.contains "layout::v0" || tokens.contains "layout::v1" ||
          tokens.contains "phase_type::primary" || tokens.contains "phase_type::conditional" then
        requireSourceFeature header 93 90 "mbarrier layout/phase_type qualifiers"
      if tokens.contains "relaxed" then requireSourceFeature header 86 90 "mbarrier relaxed qualifier"
      if tokens.contains "acquire" || tokens.contains "release" || tokens.contains "acq_rel" ||
          tokens.contains "cta" || tokens.contains "cluster" then
        requireSourceFeature header 80 80 "explicit mbarrier scope/semantics"
      if operation="try_wait" then requireSourceFeature header 78 90 "mbarrier.try_wait"
      if tokens.contains "parity" then requireSourceFeature header 71 80 "mbarrier parity modifier"
      if operation="expect_tx" || operation="complete_tx" || tokens.contains "expect_tx" then
        requireSourceFeature header 80 90 "mbarrier transaction operations"
      if operation="arrive" then
        if operands.head? matches some .sink then
          requireSourceFeature header 71 80 "mbarrier arrive sink destination"
        if decide (operands.length≥3) && !tokens.contains "noComplete" && !tokens.contains "expect_tx" then
          requireSourceFeature header 78 90 "mbarrier count without noComplete"
  | "fence"::"proxy"::rest=>
      requireSourceFeature header 75 70 "fence.proxy"
      if rest.contains "async" then requireSourceFeature header 80 90 "fence.proxy.async"
      if rest.contains "tensormap::generic" || rest.contains "generic::tensormap" then
        requireSourceFeature header 83 90 "directional tensormap proxy fence"
  | "fence"::rest=>
      requireSourceFeature header 60 70 "fence"
      if rest.contains "acquire" || rest.contains "release" then
        requireSourceFeature header 86 90 "ordinary single-direction fence"
  | _=>pure ()

def validateSourceBodyFeatures (header : PTXModuleHeader) (body : List PTX.Syntax.Statement) : M Unit:=do
  requireSourceFeature header 60 70 "connected scoped-memory source semantics"
  body.forM fun statement=>match statement with
    | .instruction _ opcode operands=>validateSourceInstructionFeatures header opcode operands
    | .scope _=>throw "nested source scope has no connected module admission"
    | .directive _=>throw "entry directive has no connected module admission"
    | .declaration _ | .label _=>pure ()

/-- Qualifier-free syntax can still select a newer feature through the
actual decoded operand TYPE. A predicate ignore-src and b16 CAS must therefore
be checked after successful decoding, not guessed from operand count. -/
def validateDecodedSourceFeatures (header : PTXModuleHeader) (instruction : Instruction) : M Unit:=do
  match instruction.opcode with
  | .cpAsync spec=>match spec.extent with
      | .ignore _=>requireSourceFeature header 75 80 "cp.async predicate ignore-src"
      | _=>pure ()
  | .atomic spec=>match spec.type with
      | .raw .w16=>requireSourceFeature header 63 70 "16-bit atomic CAS"
      | _=>pure ()
  | _=>pure ()

end PTX.Model.Source
