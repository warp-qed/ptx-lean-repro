import Frontend.Module

namespace PTX.Model.Source

/-- Shared objects belong to each CTA, local objects to each thread, and
global/constant objects to the device. Declaration checks install no values. -/
def storageOwnerSpace (declaration : StorageDecl) (thread : ThreadId) : M MemorySpace :=
  match declaration.space with
  | .sharedCTA=>pure (.shared thread.cta)
  | .local=>pure (.local thread)
  | .global=>pure (.global thread.cta.cluster.device)
  | .constant=>pure (.constant thread.cta.cluster.device)
  | _=>throw "unsupported source storage ownership"

/-- Check a fixed object's complete declared extent against the supplied
runtime address model and allocated bytes, for the actual launched owner.
This is a structural check of a supplied layout, not a native linker proof. -/
def validateSourceStorageObject (geometry : LaunchGeometry) (memory : MemoryEnvironment)
    (declaration : StorageDecl) (symbol : AddressSymbol) (bytes : Nat) : M Unit := do
  unless 0<bytes do throw "fixed source storage has an empty extent"
  let width:=memory.addressing.widths.forSpace declaration.space
  unless symbol.value.toNat+bytes≤2^width.bits do
    throw "fixed source storage exceeds its runtime state-space address width"
  unless 0<declaration.alignment ∧
      declaration.alignment &&& (declaration.alignment-1)=0 ∧
      symbol.value.toNat%declaration.alignment=0 do
    throw "fixed source storage violates its declared alignment"
  geometry.threads.forM fun thread=>do
    let owner←storageOwnerSpace declaration thread
    (List.range bytes).forM fun offset=>do
      let address : ByteAddress:=⟨owner,BitVec.ofNat 64 (symbol.value.toNat+offset)⟩
      unless memory.addressing.resolve thread declaration.space
          (BitVec.ofNat 64 (symbol.value.toNat+offset))=some address do
        throw "fixed source storage has incompatible address resolution"
      unless (memory.layout address).isSome do
        throw "fixed source storage is not allocated over its complete extent"

/-- Unsized external shared storage has no source-known extent; access bounds
remain checked by the common interpreter. An unrelocated unused declaration
does not manufacture an object: source references already require relocation. -/
def validateSourceStorageDeclaration (symbols : List AddressSymbol)
    (geometry : LaunchGeometry) (memory : MemoryEnvironment) (declaration : StorageDecl) : M Unit := do
  match declaration.bytes with
  | none=>pure ()
  | some bytes=>
      match symbols.find? (fun symbol=>symbol.name==declaration.name) with
      | none=>pure ()
      | some symbol=>validateSourceStorageObject geometry memory declaration symbol bytes

def validateSourceStorageDeclarations (declarations : List StorageDecl)
    (symbols : List AddressSymbol) (geometry : LaunchGeometry) (memory : MemoryEnvironment) : M Unit :=
  declarations.forM (validateSourceStorageDeclaration symbols geometry memory)

end PTX.Model.Source
