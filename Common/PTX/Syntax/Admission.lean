import Common.PTX.Execution.Execution

namespace PTX.Model

/-- Admission is a capability boundary, not an alternative execution or
memory model. Unsupported extensions remain implemented and tested, but do
not enter the foundational unified API until their admission obligations
have been connected. -/
def foundationIntegerWidth : IntegerWidth → Bool
  | .w16 | .w32 | .w64 => true
  | _ => false

def foundationMemoryType : ScalarType → Bool
  | .raw .w8 | .raw .w16 | .raw .w32 | .raw .w64
  | .unsigned .w8 | .unsigned .w16 | .unsigned .w32 | .unsigned .w64
  | .signed .w8 | .signed .w16 | .signed .w32 | .signed .w64 => true
  | _ => false

/-- Ordinary f32/f64 accesses are separate from the existing integer/raw gate.
In particular this does not silently enable floating atomics. -/
def foundationOrdinaryMemoryType (type : ScalarType) : Bool :=
  match type with
  | .float .f32 | .float .f64=>true
  | _=>foundationMemoryType type

def foundationRealFmaForm (format : FloatFormat) (mode : FloatMode) : Bool :=
  (format==.f32 || format==.f64) && mode.rounding.isSome &&
    mode.approximation==.precise && !mode.flushToZero && !mode.saturate

def foundationMoveType : ScalarType → Bool
  | .pred | .float .f32 | .float .f64 => true
  | .raw width | .unsigned width | .signed width => foundationIntegerWidth width
  | _ => false

def foundationRealBinaryForm (op : RealBinary) (format : FloatFormat) (mode : FloatMode) : Bool :=
  (format==.f32 || format==.f64) && mode.approximation==.precise &&
    !mode.flushToZero && !mode.saturate &&
    (match op with
      | .add | .sub | .mul=>true
      | .div=>mode.rounding.isSome
      | .min | .max=>mode.rounding.isNone)

/-- PTX9.4 scalar unary forms under the paper's existing exact-real
abstraction. Qualifiers remain represented; unsupported FTZ/packed forms
are rejected rather than silently treated as unqualified operations. -/
def foundationRealUnaryForm (op : RealUnary) (format : FloatFormat) (mode : FloatMode) : Bool :=
  (format==.f32 || format==.f64) && !mode.flushToZero && !mode.saturate &&
    match op with
    | .neg | .abs => mode.rounding.isNone && mode.approximation==.precise
    | .reciprocal | .sqrt =>
        (mode.rounding.isSome && mode.approximation==.precise) ||
          (format==.f32 && mode.rounding.isNone && mode.approximation==.approx)
    | .reciprocalSqrt => mode.rounding.isNone && mode.approximation==.approx
    | .exp2 | .log2 => format==.f32 && mode.rounding.isNone && mode.approximation==.approx

def foundationScalarReason (length : Nat) : ScalarOpcode → Option String
  | .move type _ _ =>
      if foundationMoveType type then none else some "move type is outside foundational admission"
  | .integerConvert conversion _ _ =>
      if foundationIntegerWidth conversion.sourceWidth &&
          foundationIntegerWidth conversion.destinationWidth then none
      else some "integer conversion requires supported instruction widths"
  | .integerBinary op signed width _ _ _ =>
      if foundationIntegerWidth width &&
          (match op with | .bitAnd | .bitOr | .bitXor => !signed | _ => true)
      then none else some "integer binary form is outside foundational admission"
  | .integerUnary _ width _ _ | .shift _ _ width _ _ _ =>
      if foundationIntegerWidth width then none else some "integer unary/shift width is unsupported"
  | .product part _ width _ _ _ | .integerMad part _ width _ _ _ _ =>
      if foundationIntegerWidth width && !(part == .wide && width == .w64)
      then none else some "integer product/mad width or product part is unsupported"
  | .compare comparison type dst complement _ _ _ =>
      let typeOK := match type with
        | .raw width => foundationIntegerWidth width && (comparison == .eq || comparison == .ne)
        | .unsigned width | .signed width => foundationIntegerWidth width
        | .float .f32 | .float .f64 => true
        | _ => false
      if typeOK && (match complement with | none => true | some other => other != dst)
      then none else some "comparison type or destinations are unsupported"
  | .select type _ _ _ _ =>
      if (match type with
        | .raw width | .unsigned width | .signed width=>foundationIntegerWidth width
        | .float .f32 | .float .f64=>true
        | _=>false)
      then none else some "select type is unsupported"
  | .predicateBinary .. => none
  | .branch target => if target < length then none else some "branch target lies outside the program"
  | .exit => none
  | .realFma format mode .. =>
      if foundationRealFmaForm format mode then none
      else some "unsupported floating FMA format or qualifiers"
  | .realUnary op format mode .. =>
      if foundationRealUnaryForm op format mode then none
      else some "unsupported floating unary format or qualifiers"
  | .realBinary op format mode .. =>
      if foundationRealBinaryForm op format mode then none
      else some "unsupported floating binary format or qualifiers"

def foundationAttributeForm (attributes : MemoryAttributes) : Bool :=
  attributes.proxy == .generic &&
    match attributes.semantics with
    | .weak | .volatile => attributes.scope.isNone
    | _ => attributes.scope.isSome

def foundationOrdinaryForm (isLoad : Bool) (type : ScalarType)
    (space : AddressSpace) (attributes : MemoryAttributes) : Bool :=
  foundationOrdinaryMemoryType type && foundationAttributeForm attributes &&
    (match attributes.semantics with
      | .acqRel => false
      | .release => !isLoad
      | .acquire => isLoad
      | _ => true) &&
    (match space with
      | .global | .generic | .sharedCTA | .sharedCluster => true
      | .local => attributes.semantics == .weak || attributes.semantics == .volatile
      | .constant | .param => isLoad && attributes.semantics == .weak)

def foundationAtomicForm (spec : ScalarAtomic) : Bool :=
  foundationMemoryType spec.type && scalarAtomicForm spec.operation spec.type spec.noFTZ &&
    foundationAttributeForm spec.attributes &&
    (match spec.attributes.semantics with | .weak | .volatile => false | _ => true) &&
    (match spec.space with | .generic | .global | .sharedCTA | .sharedCluster => true | _ => false) &&
    (if spec.operation == .cas then spec.replacement.isSome else spec.replacement.isNone)

def foundationMmaForm (spec : Mma16816Instruction) : Bool :=
  spec.format.isHalf && decide (((List.finRange 4).map spec.destination).Nodup) &&
    (List.finRange 4).all (fun i=>match spec.a i with | .register _=>true | _=>false) &&
    (List.finRange 2).all (fun i=>match spec.b i with | .register _=>true | _=>false) &&
    (List.finRange 4).all (fun i=>match spec.accumulator i with | .register _=>true | _=>false)

def foundationLdMatrixForm (spec : LdMatrixInstruction) : Bool :=
  spec.format.isHalf &&
    (spec.space == .generic || spec.space == .sharedCTA) &&
    decide (((List.finRange spec.count.registers).map spec.destination).Nodup)

def foundationWgmmaForm (spec : WgmmaInstruction) : Bool :=
  spec.format.isHalf &&
    decide (((List.finRange spec.n.accumulators).map spec.destination).Nodup) &&
    (match spec.scaleD with
      | .register _ | .immediate (.predicate _)=>true
      | .immediate (.bits _ value)=>value.toNat=0 || value.toNat=1
      | _=>false)

def foundationWgmmaWaitForm (wait : AsyncWait) : Bool :=
  wait.family==.wgmma && wait.completion==.full && decide (wait.pending<8)

def foundationBarrierCountForm : Option Operand → Bool
  | none => true
  | some (.register _) => true
  | some (.immediate (.bits 32 value)) => decide (0 < value.toNat ∧ value.toNat % 32 = 0)
  | some _ => false

def foundationFullCTABarrierForm (spec : BarrierInstruction) : Bool :=
  spec.mode==.sync && foundationBarrierCountForm spec.count &&
    (match spec.resource with
      | .register _=>true
      | .immediate (.bits 32 value)=>decide (value.toNat<16)
      | _=>false)

theorem full_cta_barrier_form_implies (spec : BarrierInstruction)
    (h : foundationFullCTABarrierForm spec=true) :
    spec.mode=.sync ∧ foundationBarrierCountForm spec.count=true := by
  rcases spec with ⟨mode,resource,count,aligned⟩
  cases mode <;> simp_all [foundationFullCTABarrierForm]

def foundationOrdinaryCopyForm (spec : CpAsyncInstruction) : Bool :=
  !(spec.cache==.global && spec.size != .b16)

def foundationOrdinaryCopyWaitForm (wait : AsyncWait) : Bool :=
  wait.family==.copy && wait.completion==.full


/-- Typed incoming tiled 2D TMA only; descriptor validity, transport support,
coordinates, resolved owners and alignment remain checked by the evaluator.
Other dimensions/modes have no silent lowering through this constructor. -/
def foundationTma2DForm (spec : Tma2DInstruction) : Bool :=
  (spec.destinationSpace==.sharedCTA || spec.destinationSpace==.sharedCluster) &&
    (spec.barrierSpace==.generic || spec.barrierSpace==.sharedCTA || spec.barrierSpace==.sharedCluster)

/-- Non-tensor, non-multicast bulk forms represented by the retained evaluator.
Dynamic alignment, size, ranges and owners remain evaluator checks. -/
def foundationBulkCopyForm (spec : BulkCopyInstruction) : Bool :=
  (match spec.semantics with
    | .weak=>true
    | .relaxed scope=>if spec.route==.ctaToCluster then scope==.cta || scope==.cluster else true) &&
  (if spec.route==.ctaToGlobal then spec.barrier.isNone
   else spec.barrier.any (fun pair=>pair.1==.generic || pair.1==.sharedCTA || pair.1==.sharedCluster)) &&
  (if spec.route==.ctaToCluster then spec.cachePolicy.isNone else true)

def foundationCopyMBarrierForm (spec : CopyMBarrierInstruction) : Bool :=
  spec.space==.generic || spec.space==.sharedCTA

def foundationBulkWaitForm (wait : AsyncWait) : Bool := wait.family==.bulkCopy

/-- Lowered parameter symbols are typed address immediates. Dynamic registers
are checked by the actual evaluator; special registers and non-bit values
cannot stand in for a parameter-space address. Source syntax/provenance is
additionally checked by the whole-entry frontend. -/
def foundationCvtaParamForm (spec : CvtaParamInstruction) : Bool:=
  match spec.source with
  | .register _=>true
  | .immediate (.bits width _)=>width==spec.width.bits
  | _=>false

/-- Same ordinary memory semantics and scalar component forms. Distinct
load destinations are a declared capability boundary, not an ISA claim about
all repeated-register source programs. -/
def foundationVectorShape (count : OrdinaryVectorCount) (type : ScalarType)
    (space : AddressSpace) : Bool :=
  ordinaryVectorComponentType type &&
    match type.memoryBytes with
    | none=>false
    | some bytes=>
      (count != .v8 || bytes==4) &&
      (count.lanes*bytes≤16 || space==.global || space==.generic)


/-- A capability boundary for represented integer/raw declared-register
transfers. Floating bit reinterpretation and unsupported memory types do
not become admitted by using this wrapper. -/
def foundationRegisterMemoryWidth (type : ScalarType) (physical : Nat) : Bool :=
  foundationMemoryType type &&
    (physical==16 || physical==32 || physical==64) &&
    match integerMemoryWidth type with
    | some width=>decide (width.bits≤physical)
    | none=>false

def foundationRegisterMemoryForm : RegisterMemoryOpcode → Bool
  | .load spec=>
      foundationOrdinaryForm true spec.load.type spec.load.space spec.load.attributes &&
      foundationRegisterMemoryWidth spec.load.type spec.registerWidth
  | .store spec=>
      foundationOrdinaryForm false spec.store.type spec.store.space spec.store.attributes &&
      foundationRegisterMemoryWidth spec.store.type spec.registerWidth &&
      (match spec.store.value with | .register _=>true | _=>false)
  | .vectorLoad spec=>
      foundationOrdinaryForm true spec.load.type spec.load.space spec.load.attributes &&
      foundationVectorShape spec.load.count spec.load.type spec.load.space &&
      decide (((List.finRange spec.load.count.lanes).map spec.load.destination).Nodup) &&
      (List.finRange spec.load.count.lanes).all
        (fun i=>foundationRegisterMemoryWidth spec.load.type (spec.registerWidth i))
  | .vectorStore spec=>
      foundationOrdinaryForm false spec.store.type spec.store.space spec.store.attributes &&
      foundationVectorShape spec.store.count spec.store.type spec.store.space &&
      (List.finRange spec.store.count.lanes).all (fun i=>
        foundationRegisterMemoryWidth spec.store.type (spec.registerWidth i) &&
        (match spec.store.source i with | .register _=>true | _=>false))

def foundationOpcodeReason (length : Nat) : Opcode → Option String
  | .registerMemory spec =>
      if foundationRegisterMemoryForm spec then none
      else some "unsupported ordinary declared-register memory transfer"
  | .scalar opcode => foundationScalarReason length opcode
  | .realConversion spec =>
      if realConversionForm spec &&
          (match spec.source with
            | .register _=>true
            | .immediate (.real format _)=>
                (format==.f32 || format==.f64) && format==spec.sourceFormat
            | _=>false) then none
      else some "unsupported exact-real scalar float conversion"
  | .addressConversion spec =>
      if ordinaryCvtaSpace spec.space &&
          (match spec.direction,spec.source with
            | _,.register _=>true
            | .toGeneric,.immediate (.bits width _)=>width==spec.width.bits
            | _,_=>false) then none
      else some "unsupported cvta direction, space or address operand"
  | .cvtaParam spec =>
      if foundationCvtaParamForm spec then none
      else some "cvta.param requires a width-correct address immediate or register"
  | .load spec =>
      if foundationOrdinaryForm true spec.type spec.space spec.attributes
      then none else some "ordinary load form is outside foundational admission"
  | .store spec =>
      if foundationOrdinaryForm false spec.type spec.space spec.attributes &&
          (match spec.value with | .register _ => true | _ => false)
      then none else some "ordinary store requires a supported form and register source"
  | .vectorLoad spec =>
      if foundationOrdinaryForm true spec.type spec.space spec.attributes &&
          foundationVectorShape spec.count spec.type spec.space &&
          decide (((List.finRange spec.count.lanes).map spec.destination).Nodup)
      then none else some "unsupported ordinary vector load form"
  | .vectorStore spec =>
      if foundationOrdinaryForm false spec.type spec.space spec.attributes &&
          foundationVectorShape spec.count spec.type spec.space &&
          (List.finRange spec.count.lanes).all (fun i=>match spec.source i with
            | .register _=>true | _=>false)
      then none else some "unsupported ordinary vector store form or non-register component"
  | .atomic spec =>
      if foundationAtomicForm spec then none else some "scalar atomic form is outside foundational admission"
  | .shuffle spec =>
      if spec.predicateDst.all (fun dst=>dst != spec.dst) then none
      else some "shuffle output and predicate destinations must differ"
  | .mbarrier spec =>
      if decide spec.formValid then none else some "unsupported explicit mbarrier instruction form"
  | .cpAsync spec =>
      if foundationOrdinaryCopyForm spec then none
      else some "unsupported ordinary cp.async cache/size combination"
  | .copyWaitAll => none
  | .bulkCopy spec =>
      if foundationBulkCopyForm spec then none else some "unsupported bulk-copy route, completion or scope form"
  | .copyMBarrier spec =>
      if foundationCopyMBarrierForm spec then none else some "unsupported copy-mbarrier state space"
  | .tensorMapReplace spec =>
      if tensorMapReplaceSpace spec.space then none
      else some "unsupported tensor-map replacement state space"
  | .tma2D spec =>
      if foundationTma2DForm spec then none else some "unsupported incoming tiled 2D TMA state space"
  | .wgmma spec =>
      if foundationWgmmaForm spec then none else some "unsupported dense half-to-f32 WGMMA form"
  | .wgmmaFence => none
  | .mma16816 spec =>
      if foundationMmaForm spec then none else some "unsupported synchronous m16n8k16 form"
  | .ldMatrix spec =>
      if foundationLdMatrixForm spec then none else some "unsupported m8n8.b16 ldmatrix form"
  | .asyncCommit _ => none
  | .asyncWait wait =>
      if foundationWgmmaWaitForm wait || foundationOrdinaryCopyWaitForm wait || foundationBulkWaitForm wait then none
      else some "unsupported async-wait family, completion mode or pending count"
  | .fence _ _ => none
  | .proxyFence (.async _) | .proxyFence (.tensormapRelease _)
  | .proxyFence (.tensormapAcquire _ _) | .aliasFence => none
  | .barrier spec =>
      if foundationFullCTABarrierForm spec then none
      else some "only supported full-CTA sync barrier forms are admitted"

/-- The unified capability gate admits exactly explicit mbarrier forms
implemented by the existing evaluator; lifecycle and matching remain in the
unchanged CandidateConstraints.mbarriers field. -/
theorem foundation_mbarrier_admitted_iff (length : Nat) (spec : MBarrierInstruction) :
    foundationOpcodeReason length (.mbarrier spec)=none ↔ spec.formValid := by
  simp [foundationOpcodeReason]

#print axioms foundation_mbarrier_admitted_iff

structure ProgramAdmissionFailure where
  instruction : Nat
  reason : String
  deriving DecidableEq, Repr

/-- Check the whole program, including instructions on unreachable branches.
Failure reports an instruction index and never yields an empty fallback. -/
def checkFoundationInstructions (length index : Nat) :
    List Instruction → Except ProgramAdmissionFailure Unit
  | [] => .ok ()
  | instruction::rest =>
      match foundationOpcodeReason length instruction.opcode with
      | some reason => .error ⟨index,reason⟩
      | none => checkFoundationInstructions length (index+1) rest

def checkFoundationProgram (program : List Instruction) : Except ProgramAdmissionFailure Unit :=
  checkFoundationInstructions program.length 0 program

theorem checkFoundationInstructions_ok_iff (length index : Nat) (program : List Instruction) :
    checkFoundationInstructions length index program=.ok () ↔
      ∀ instruction ∈ program,foundationOpcodeReason length instruction.opcode=none := by
  induction program generalizing index with
  | nil => simp [checkFoundationInstructions]
  | cons instruction rest ih =>
    cases h : foundationOpcodeReason length instruction.opcode with
    | none => simp [checkFoundationInstructions,h,ih]
    | some reason => simp [checkFoundationInstructions,h]

theorem checkFoundationProgram_ok_iff (program : List Instruction) :
    checkFoundationProgram program=.ok () ↔
      ∀ instruction ∈ program,foundationOpcodeReason program.length instruction.opcode=none :=
  checkFoundationInstructions_ok_iff program.length 0 program

/-- Static model admission. Source decoding, ABI parameter-byte contents,
initialized inputs and any external PTX UB assumption belong to launch Pre
and its separately checked source correspondence, never to an output oracle. -/
structure KernelAdmitted (kernel : KernelLaunch) : Prop where
  geometry : kernel.geometry.structuralValidity
  instructions : checkFoundationProgram kernel.program=.ok ()
  addressWindows : kernel.memory.addressing.compatibleWindows

end PTX.Model
