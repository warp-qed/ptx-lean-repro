import Frontend.Launch

namespace PTX.Model.Source

/-- Materialize declared data for one explicit module-load operation. Ordinary kernel launches accept
the runtime's current initial map and do not reapply these initializers. -/
noncomputable def sourceModuleInitializationWrites (declarations : List StorageDecl)
    (symbols : List AddressSymbol) (device : Nat) (memory : MemoryEnvironment) :
    M (List (PhysicalByte × SymbolicByte)) := do
  let groups←declarations.mapM fun declaration=>do
    let some initialization:=declaration.initialization | pure []
    let owner←match declaration.space with
      | .global=>pure (MemorySpace.global device)
      | .constant=>pure (MemorySpace.constant device)
      | _=>throw "module initialization requires global or constant storage"
    let some bytes:=declaration.bytes | throw "initialized module object has no fixed extent"
    let some symbol:=symbols.find? (fun symbol=>symbol.name==declaration.name)
      | throw s!"missing module initialization relocation {declaration.name}"
    unless 0<bytes ∧ symbol.value.toNat+bytes≤2^(memory.addressing.widths.forSpace declaration.space).bits do
      throw "module initialization exceeds its state-space address width"
    unless 0<declaration.alignment ∧ symbol.value.toNat%declaration.alignment=0 do
      throw "module initialization violates declared storage alignment"
    (List.range bytes).mapM fun offset=>do
      let address : ByteAddress:=⟨owner,BitVec.ofNat 64 (symbol.value.toNat+offset)⟩
      let some physical:=memory.layout address | throw "module initialization byte is not allocated"
      pure (physical,(initialization.byte offset).symbolic)
  let writes:=groups.flatten
  unless (writes.map Prod.fst).Nodup do
    throw "module initialization objects alias the same physical byte"
  pure writes

noncomputable def initializeSourceModuleStorage (declarations : List StorageDecl)
    (symbols : List AddressSymbol) (device : Nat) (memory : MemoryEnvironment)
    (initial : InitialMemory) : M InitialMemory := do
  let writes←sourceModuleInitializationWrites declarations symbols device memory
  pure (fun byte=>((writes.find? (fun item=>item.1==byte)).map Prod.snd).getD (initial byte))

/-- Finite source metadata is kept separate from materialization. This
also allows proofs to normalize the checked schema before interpreting
rational initializer values as reals. -/
noncomputable def decodeSourceModuleStorage (sourceModule : PTX.Syntax.Module)
    (symbols : List AddressSymbol) (model : SourceModelConfig) :
    M (PTXModuleHeader × List StorageDecl) := do
  let source←decodeSingleEntryModule sourceModule symbols model
  pure (source.header,source.abi.globals)

/-- A checked single-entry source module supplies the declarations and
initializers. Relocations/layout are explicit inputs; no Oracle, Pre or Post
selects the initializer bytes. This models module data loading, not a full
native dynamic linker or concurrent host modifications. -/
noncomputable def decodeSourceModuleInitialMemory (sourceModule : PTX.Syntax.Module)
    (symbols : List AddressSymbol) (model : SourceModelConfig) (device : Nat)
    (memory : MemoryEnvironment) (initial : InitialMemory) : M InitialMemory := do
  let (header,declarations)←decodeSourceModuleStorage sourceModule symbols model
  validateSourceAddressWidths header memory.addressing.widths
  initializeSourceModuleStorage declarations symbols device memory initial

end PTX.Model.Source
