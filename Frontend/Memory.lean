import Frontend.TensorMapReplace
import Frontend.Scalar
import Frontend.Real
import Frontend.RealConversion
import Frontend.Matrix
import Frontend.Wgmma
import Frontend.MBarrier

import Frontend.CTABarrier
import Frontend.Fence
import Frontend.Shuffle
import Frontend.Predicate
import Frontend.AddressConversion

namespace PTX.Model.Source

def sourceAddressSpace : String → M AddressSpace
  | "global" => pure .global | "const" => pure .constant
  | "local" => pure .local | "param" | "param::entry" => pure .param
  | "shared" | "shared::cta" => pure .sharedCTA
  | "shared::cluster" => pure .sharedCluster
  | name => throw s!"unsupported entry address space {name}"

def sourceMemoryType (token : String) : M ScalarType := do
  let type ← sourceScalarType token
  match type with
  | .pred | .raw .w128 | .float .f16 | .float .bf16 | .float .tf32 =>
      throw "unsupported scalar load/store type; half data uses .b16 and wide data needs decomposition"
  | _ => pure type

def ordinarySemantics (isLoad : Bool) : String → M MemorySemantics
  | "weak" => pure .weak | "volatile" => pure .volatile | "relaxed" => pure .relaxed
  | "acquire" => if isLoad then pure .acquire else throw "store cannot acquire"
  | "release" => if isLoad then throw "load cannot release" else pure .release
  | _ => throw "unsupported ordinary memory semantics"

def ordinaryQualifiers (isLoad : Bool) (tokens : List String) :
    M (MemoryAttributes × AddressSpace × ScalarType) := do
  let type ← match tokens.getLast? with
    | some token => sourceMemoryType token
    | none => throw "missing memory type"
  let qualifiers := tokens.dropLast
  let (semantics,scope,space) ← match qualifiers with
    | [] => pure (MemorySemantics.weak,none,AddressSpace.generic)
    | ["weak"] => pure (.weak,none,.generic)
    | ["volatile"] => pure (.volatile,none,.generic)
    | ["weak",space] => pure (.weak,none,← sourceAddressSpace space)
    | ["volatile",space] => pure (.volatile,none,← sourceAddressSpace space)
    | [space,"weak"] => pure (.weak,none,← sourceAddressSpace space)
    | [space,"volatile"] => pure (.volatile,none,← sourceAddressSpace space)
    | [space] => pure (.weak,none,← sourceAddressSpace space)
    | [sem,scope] => pure (← ordinarySemantics isLoad sem,some (← sourceScope scope),.generic)
    -- State-first spellings occur in the normative ld/st examples. Retain
    -- every token and apply the same semantics, scope and space checks.
    | [space,"relaxed",scope] =>
        pure (.relaxed,some (← sourceScope scope),← sourceAddressSpace space)
    | [space,"acquire",scope] =>
        pure (← ordinarySemantics isLoad "acquire",some (← sourceScope scope),
          ← sourceAddressSpace space)
    | [space,"release",scope] =>
        pure (← ordinarySemantics isLoad "release",some (← sourceScope scope),
          ← sourceAddressSpace space)
    | [sem,scope,space] =>
        pure (← ordinarySemantics isLoad sem,some (← sourceScope scope),← sourceAddressSpace space)
    | _ => throw "unsupported ordinary memory qualifiers"
  if semantics = .weak ∨ semantics = .volatile then
    unless scope.isNone do throw "weak/volatile memory forms have no explicit scope"
  else
    unless scope.isSome do throw "strong memory form requires scope"
  if !isLoad ∧ (space = .constant ∨ space = .param) then
    throw "entry stores cannot target constant/entry-parameter space"
  match semantics with
  | .weak => pure ()
  | .volatile =>
      unless space = .generic ∨ space = .global ∨ space = .sharedCTA ∨
          space = .sharedCluster ∨ space = .local do throw "invalid volatile memory space"
  | _ =>
      unless space = .generic ∨ space = .global ∨ space = .sharedCTA ∨
          space = .sharedCluster do throw "strong ordinary access requires global/shared space"
  pure (⟨semantics,scope,.generic⟩,space,type)

/-- Vector syntax must precede the component type. No qualifier is dropped:
all remaining tokens are validated by ordinaryQualifiers. -/
def ordinaryVectorSuffix (tokens : List String) :
    Option OrdinaryVectorCount × List String :=
  match tokens.reverse with
  | type::"v2"::rest=>(some .v2,(type::rest).reverse)
  | type::"v4"::rest=>(some .v4,(type::rest).reverse)
  | type::"v8"::rest=>(some .v8,(type::rest).reverse)
  | _=>(none,tokens)

/-- Recover the actual PTX declaration width. A wider register is
represented in the memory opcode rather than silently narrowed in the parser. -/
def ordinaryMemoryRegisterInfo (env : OperandEnvironment) (type : ScalarType) :
    PTX.Syntax.Operand → M (Nat × Register)
  | .register name | .symbol name=>do
      let (declaredWidth,register)←regInfo env.registers name
      let memoryWidth:=sourceTypeBits type
      unless memoryWidth≤declaredWidth do throw "ordinary memory register is narrower than instruction type"
      if declaredWidth !=memoryWidth then
        unless foundationRegisterMemoryWidth type declaredWidth do
          throw "unsupported declared-register width or floating bit reinterpretation"
      pure (declaredWidth,register)
  | _=>throw "ordinary memory data operand requires a declared register"

def ordinaryVectorRegisterInfo (env : OperandEnvironment) (type : ScalarType) (count : Nat) :
    PTX.Syntax.Operand → M (Fin count → Nat × Register)
  | .vector operands=>do
      let registers←operands.mapM (ordinaryMemoryRegisterInfo env type)
      if h : registers.length=count then
        pure (fun i=>registers[i.val]'(by rw [h];exact i.isLt))
      else throw s!"ordinary vector requires exactly {count} registers"
  | _=>throw "ordinary vector requires an explicit register tuple"

/-- Whole-instruction shape restrictions. Runtime address resolution also
checks the storage for a generic address; it cannot be guessed here. -/
def ordinaryVectorSourceShape (count : OrdinaryVectorCount) (type : ScalarType)
    (space : AddressSpace) : M Unit:=do
  let bytes←match type.memoryBytes with
    | some bytes=>pure bytes
    | none=>throw "vector component has no memory encoding"
  if count==.v8 && bytes != 4 then throw "v8 requires a 32-bit component"
  if count.lanes*bytes>16 then
    unless space=.global ∨ space=.generic do
      throw "32-byte vector form requires global or generic global storage"

def decodeEntryOrdinaryMemory (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  match opcodeTokens opcode,operands with
  | "ld" :: tokens,[dst,address] =>
      let (vector,tokens):=ordinaryVectorSuffix tokens
      let (attributes,space,type)←ordinaryQualifiers true tokens
      let address←memoryOperand env address
      match vector with
      | none=>
        let (declaredWidth,destination)←ordinaryMemoryRegisterInfo env type dst
        let load : ScalarLoad:=⟨type,space,attributes,destination,address⟩
        if declaredWidth=sourceTypeBits type then return .load load
        else return .registerMemory (.load ⟨load,declaredWidth⟩)
      | some count=>
        ordinaryVectorSourceShape count type space
        let registers←ordinaryVectorRegisterInfo env type count.lanes dst
        let destination:=fun i=>(registers i).2
        unless ((List.finRange count.lanes).map destination).Nodup do
          throw "vector loads with repeated destination registers are not supported"
        let load : VectorLoad:=⟨count,type,space,attributes,destination,address⟩
        if (List.finRange count.lanes).all (fun i=>(registers i).1==sourceTypeBits type) then
          return .vectorLoad load
        else return .registerMemory (.vectorLoad ⟨load,fun i=>(registers i).1⟩)
  | "st" :: tokens,[address,value] =>
      let (vector,tokens):=ordinaryVectorSuffix tokens
      let (attributes,space,type)←ordinaryQualifiers false tokens
      let address←memoryOperand env address
      match vector with
      | none=>
        let (declaredWidth,source)←ordinaryMemoryRegisterInfo env type value
        let store : ScalarStore:=⟨type,space,attributes,.register source,address⟩
        if declaredWidth=sourceTypeBits type then return .store store
        else return .registerMemory (.store ⟨store,declaredWidth⟩)
      | some count=>
        ordinaryVectorSourceShape count type space
        let registers←ordinaryVectorRegisterInfo env type count.lanes value
        let store : VectorStore:=⟨count,type,space,attributes,
          fun i=>.register (registers i).2,address⟩
        if (List.finRange count.lanes).all (fun i=>(registers i).1==sourceTypeBits type) then
          return .vectorStore store
        else return .registerMemory (.vectorStore ⟨store,fun i=>(registers i).1⟩)
  | _,_=>throw "unsupported ordinary memory form"

def sourceAtomicOperator : String → M AtomicOperator
  | "add" => pure .add | "inc" => pure .inc | "dec" => pure .dec
  | "min" => pure .min | "max" => pure .max
  | "and" => pure .bitAnd | "or" => pure .bitOr | "xor" => pure .bitXor
  | "exch" => pure .exchange | "cas" => pure .cas
  | name => throw s!"unsupported atomic operation {name}"

def sourceAtomicSemantics : String → M MemorySemantics
  | "relaxed" => pure .relaxed | "acquire" => pure .acquire
  | "release" => pure .release | "acq_rel" => pure .acqRel
  | name => throw s!"unsupported atomic semantics {name}"

def atomicPrefix (tokens : List String) : M (MemoryAttributes × AddressSpace) := do
  let (semantics,scope,space) ← match tokens with
    | [] => pure (MemorySemantics.relaxed,Scope.gpu,AddressSpace.generic)
    | [space] => pure (.relaxed,.gpu,← sourceAddressSpace space)
    | [sem,scope] => pure (← sourceAtomicSemantics sem,← sourceScope scope,.generic)
    | [space,sem,scope] =>
        pure (← sourceAtomicSemantics sem,← sourceScope scope,← sourceAddressSpace space)
    | _ => throw "unsupported atomic qualifiers"
  unless space = .generic ∨ space = .global ∨ space = .sharedCTA ∨ space = .sharedCluster do
    throw "atomic operation requires global/shared storage"
  pure (⟨semantics,some scope,.generic⟩,space)

/-- Scalar atom only. Reduction instructions are not decoded as an atom with
a discarded destination: their event kind/semantics need their own backend. -/
def decodeScalarAtomic (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  let tokens ← match opcodeTokens opcode with
    | "atom" :: rest => pure rest
    | _ => throw "scalar atom opcode required"
  let type ← match tokens.getLast? with
    | some token => sourceScalarType token
    | none => throw "missing atom type"
  unless sourceTypeBits type ≤ 64 do throw "wide atomic source operands not implemented"
  let tokens := tokens.dropLast
  let noFTZ := tokens.getLast? = some "noftz"
  let tokens := if noFTZ then tokens.dropLast else tokens
  let operation ← match tokens.getLast? with
    | some token => sourceAtomicOperator token
    | none => throw "missing atom operation"
  unless scalarAtomicForm operation type noFTZ do throw "invalid scalar atom type/operator/qualifiers"
  let (attributes,space) ← atomicPrefix tokens.dropLast
  let (dst,address,argument,replacement) ←
    if operation = .cas then
      match operands with
      | [dst,address,argument,replacement] => pure (dst,address,argument,some replacement)
      | _ => throw "CAS requires destination, address, compare and replacement"
    else
      match operands with
      | [dst,address,argument] => pure (dst,address,argument,none)
      | _ => throw "atom requires destination, address and argument"
  let dst ← match dst with
    | .sink => pure none
    | register => do pure (some (← destinationRegister env (sourceTypeBits type) register))
  return .atomic ⟨type,space,attributes,noFTZ,dst,← memoryOperand env address,
    ← typedSourceOperand env type argument,← replacement.mapM (typedSourceOperand env type),operation⟩

noncomputable def decodeEntryOpcode (env : OperandEnvironment) (labels : List (String × Nat))
    (opcode : String) (operands : List PTX.Syntax.Operand) : M Opcode :=
  match opcodeTokens opcode with
  | "tensormap" :: "replace" :: _ =>
      (decodeTensorMapReplace env opcode operands).map Opcode.tensorMapReplace
  | "cvta" :: _ => decodeAddressConversionOpcode env opcode operands
  | "setp" :: _ => decodeSetpOpcode env opcode operands
  | "selp" :: _ => decodeSelpOpcode env opcode operands
  | "ld" :: _ | "st" :: _ => decodeEntryOrdinaryMemory env opcode operands
  | "atom" :: _ => decodeScalarAtomic env opcode operands
  | "fence" :: _ | "membar" :: _ => decodeFenceOpcode opcode operands env
  | "mma" :: _ => decodeMma16816Opcode env opcode operands
  | "wgmma" :: _ => decodeWgmmaOpcode env opcode operands
  | "rcp" :: _ | "sqrt" :: _ | "rsqrt" :: _ | "lg2" :: _
  | "fma" :: _ | "ex2" :: _ => decodeEntryRealOpcode env opcode operands
  | ["mov","f32"] | ["mov","f64"] => decodeEntryRealOpcode env opcode operands
  | [_,"f32"] | [_,"f64"]=>decodeEntryRealOpcode env opcode operands
  | ["add",rounding,type] | ["sub",rounding,type]
  | ["mul",rounding,type] | ["div",rounding,type]=>
      if type="f32" ∨ type="f64" then decodeEntryRealOpcode env opcode operands
      else decodeEntryScalarOpcode env labels opcode operands
  | "mad" :: _ => decodeIntegerMadOpcode env opcode operands
  | "cvt" :: _ => decodeNumericConversionOpcode env opcode operands
  | "cp" :: _ => decodeCopyOpcode env opcode operands
  | "shfl" :: _ => decodeShuffleOpcode env opcode operands
  | "mbarrier" :: _ => decodeMBarrierOpcode env opcode operands
  | "bar" :: _ | "barrier" :: _ => decodeFullCTABarrierOpcode env opcode operands
  | _ => decodeEntryScalarOpcode env labels opcode operands

noncomputable def decodeEntryInstruction (env : OperandEnvironment) (labels : List (String × Nat)) :
    PTX.Syntax.Statement → M Instruction
  | .instruction guard opcode operands => do
      let predicate ← guard.mapM fun (name,negate) => do
        return { register := ← typedRegister env.registers 1 name,negate := negate }
      return ⟨predicate,← decodeEntryOpcode env labels opcode operands⟩
  | _ => throw "instruction statement required"

end PTX.Model.Source
