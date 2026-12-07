import Frontend.Memory
import Frontend.StorageInitializers
namespace PTX.Model.Source

/-- State space, complete fixed extent and module-load initialization remain
attached to each declared object. External/shared/local objects have no
module initializer; an unsized external object has no source-known extent. -/
structure StorageDecl where
  name : String
  alignment : Nat
  space : AddressSpace
  bytes : Option Nat
  initialization : Option StorageInitialization := none
  deriving DecidableEq, Repr

def storageAlignment (text : String) : M Nat := do
  let (value,_)←intLit text text.toList
  unless 0<value ∧ value &&& (value-1)=0 do
    throw "storage alignment must be a nonzero power of two"
  pure value

def storageElementBytes (token : String) : M Nat := do
  let type←if token.toList.head?=some '.' then
      sourceScalarType (String.ofList (token.toList.drop 1))
    else throw "storage declaration type requires a dot"
  match type with
  | .pred | .float .bf16 | .float .tf32=>
      throw "storage requires a connected fundamental byte-addressable type"
  | .unsigned .w128 | .signed .w128=>
      throw "128-bit integer storage is not a fundamental PTX type"
  | .raw width | .unsigned width | .signed width=>pure width.bytes
  | .float format=>pure format.bytes

def storageTypeDescription (tokens : List String) : M (Nat × Nat × String × List String) := do
  let (lanes,tokens):=match tokens with
    | ".v2"::rest=>(2,rest)
    | ".v4"::rest=>(4,rest)
    | rest=>(1,rest)
  let type::rest:=tokens | throw "storage declaration needs a fundamental type"
  let bytes←storageElementBytes type
  unless lanes*bytes≤16 do throw "storage vector exceeds128 bits"
  pure (lanes,bytes,type,rest)

/-- A vector reserves all components and uses aggregate default alignment. -/
def storageTypeAndTail (tokens : List String) : M (Nat × List String) := do
  let (lanes,bytes,_,rest)←storageTypeDescription tokens
  pure (lanes*bytes,rest)

def storageArrayElements (tokens : List String) : M Nat := do
  pure (←storageFixedDimensions tokens).prod

/-- Connected fixed shared/local and global/constant declarations. Module
initializers are retained here and applied only by the module-load interface,
never by an ordinary kernel launch. Unsupported expressions are errors. -/
def decodeStorageDecl (moduleScope : Bool) (tokens : List String) : M StorageDecl := do
  let (linked,tokens):=match tokens with
    | ".visible"::rest | ".weak"::rest=>(true,rest)
    | rest=>(false,rest)
  let (external,tokens):=match tokens with
    | ".extern"::rest=>(true,rest)
    | rest=>(false,rest)
  let (space,tokens)←match tokens with
    | ".shared"::rest | ".shared::cta"::rest=>pure (AddressSpace.sharedCTA,rest)
    | ".local"::rest=>
        if moduleScope then throw "module-scoped local storage is outside the connected ABI"
        else pure (AddressSpace.local,rest)
    | ".global"::rest=>pure (AddressSpace.global,rest)
    | ".const"::rest=>pure (AddressSpace.constant,rest)
    | _=>throw "storage state space has no connected declaration semantics"
  if linked then
    unless moduleScope ∧ !external ∧ (space=.global ∨ space=.constant) do
      throw "storage linkage is outside the connected module declaration forms"
  let (alignment,tokens)←match tokens with
    | ".align"::value::rest=>pure (some (←storageAlignment value),rest)
    | rest=>pure (none,rest)
  let (lanes,componentBytes,type,tokens)←storageTypeDescription tokens
  let name::tokens:=tokens | throw "storage declaration needs a symbol"
  unless !name.isEmpty do throw "empty storage symbol"
  let elementBytes:=lanes*componentBytes
  let alignment:=alignment.getD elementBytes
  let extent:=tokens.takeWhile (· != "=")
  let initializerTokens:=tokens.dropWhile (· != "=")
  if external then
    unless initializerTokens.isEmpty do throw "external storage cannot have an initializer"
    if space=.sharedCTA then
      unless extent=["[","]"] do throw "only unsized external shared storage is connected"
      return ⟨name,alignment,space,none,none⟩
    unless space=.global ∨ space=.constant do
      throw "external storage space is outside the connected ABI"
    if extent=["[","]"] then return ⟨name,alignment,space,none,none⟩
    let count←storageArrayElements extent
    return ⟨name,alignment,space,some (elementBytes*count),none⟩
  if space=.global ∨ space=.constant then
    let tree←match initializerTokens with
      | []=>pure none
      | "="::rest=>pure (some (←parseStorageInitializer rest))
      | _=>throw "malformed storage initializer"
    if type=".f16" && tree.isSome then throw "explicit f16 storage initializer is not a PTX form"
    let dimensions←storageDimensions extent tree
    let shape:=dimensions++(if lanes=1 then [] else [lanes])
    let explicitBytes←match tree with
      | none=>pure []
      | some tree=>encodeStorageInitializer type componentBytes shape tree 0
    return ⟨name,alignment,space,some (elementBytes*dimensions.prod),some ⟨explicitBytes⟩⟩
  unless initializerTokens.isEmpty do throw "shared/local storage cannot have an initializer"
  let count←storageArrayElements extent
  pure ⟨name,alignment,space,some (elementBytes*count),none⟩

end PTX.Model.Source
