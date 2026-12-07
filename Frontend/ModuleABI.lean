import Frontend.LaunchDirectives
import Frontend.CollectiveRegisterTypes
import Frontend.ProtocolRegisterTypes
namespace PTX.Model.Source

/-- Module storage in the connected modern ABI; entry-local storage is
collected by the flat body indexer and merged below. -/
def decodeModuleGlobals (globals : List (List String)) : M (List StorageDecl):=do
  let declarations←globals.mapM (decodeStorageDecl true)
  unless (declarations.map StorageDecl.name).Nodup do throw "duplicate module storage symbol"
  pure declarations

def addressSymbolKey (symbol : AddressSymbol) : String × Nat × BitVec 64:=
  (symbol.name,symbol.width,symbol.value)

/-- Recover a valid abstract ABI placement FROM the explicitly supplied
address relocations and actual declarations. Values of parameters, ordinary
loads, tensors and desired outputs are never inputs to this function.
This does not assert that canonical packing is the driver's only ABI. -/
def parameterLayoutFromSymbols (declarations : List ParameterDecl) (symbols : List AddressSymbol)
    (width : AddressWidth) : M ParameterLayout:=do
  unless (symbols.map AddressSymbol.name).Nodup do throw "duplicate address relocation name"
  let slots←declarations.mapM fun declaration=>do
    let some symbol:=symbols.find? (fun symbol=>symbol.name==declaration.name)
      | throw s!"missing parameter address relocation {declaration.name}"
    unless symbol.width=width.bits do throw "parameter address relocation width disagrees with address_size"
    pure (ParameterSlot.mk declaration symbol.value.toNat)
  let bytes:=slots.foldl (fun size slot=>max size (slot.offset+slot.declaration.bytes)) 0
  let alignment:=slots.foldl (fun alignment slot=>max alignment slot.declaration.storageAlignment) 1
  let layout : ParameterLayout:=⟨slots,bytes,alignment⟩
  unless layout.validFor declarations width do
    throw "parameter address placement violates declared size/alignment/nonoverlap or address_size"
  pure layout

structure SourceEntryABI where
  parameters : List ParameterDecl
  layout : ParameterLayout
  globals : List StorageDecl
  launch : SourceLaunchConstraints
  deriving DecidableEq, Repr

def namedAddressBase (classes : List RegClass) : PTX.Syntax.Operand → Option String
  | .symbol name=>
      if (regMatches classes 0 name.toList).isEmpty then some name else none
  | .offset _ (.symbol name) _=>
      if (regMatches classes 0 name.toList).isEmpty then some name else none
  | _=>none

def memorySymbolName (classes : List RegClass) : PTX.Syntax.Operand → Option String
  | .address [base]=>namedAddressBase classes base
  | _=>none

def validateNamedStorageAddress (parameters : List ParameterDecl) (storage : List StorageDecl)
    (classes : List RegClass) (expected : AddressSpace) (operand : PTX.Syntax.Operand) : M Unit:=do
  let some name:=memorySymbolName classes operand | pure ()
  if parameters.any (fun parameter=>parameter.name==name) then
    unless expected=.param do throw "entry-parameter symbol used in the wrong address space; use cvta for a generic address"
  else if let some declaration:=storage.find? (fun declaration=>declaration.name==name) then
    unless expected=declaration.space ∨
        (expected=.sharedCluster ∧ declaration.space=.sharedCTA) do
      throw "storage symbol used in the wrong address space; generic addressing requires cvta"
  else pure ()

def instructionStorageSpace (tokens : List String) : AddressSpace :=
  if tokens.contains "param" || tokens.contains "param::entry" then .param
  else if tokens.contains "global" then .global
  else if tokens.contains "const" then .constant
  else if tokens.contains "local" then .local
  else if tokens.contains "shared::cluster" then .sharedCluster
  else if tokens.contains "shared" || tokens.contains "shared::cta" then .sharedCTA
  else .generic

/-- Named operands denote addresses in their declaration's space, not the
value held in a pointer parameter. Dynamic register pointers remain checked
by their actual instruction and runtime address environment. -/
def validateNamedStorageInstruction (parameters : List ParameterDecl) (storage : List StorageDecl)
    (classes : List RegClass) : PTX.Syntax.Statement → M Unit
  | .instruction _ opcode operands=>do
      let tokens:=opcodeTokens opcode
      let check:=validateNamedStorageAddress parameters storage classes
      match tokens,operands with
      | "ld"::qualifiers,[_,address] | "st"::qualifiers,[address,_]=>
          check (instructionStorageSpace qualifiers) address
      | "atom"::qualifiers,_::address::_=>check (instructionStorageSpace qualifiers) address
      | "ldmatrix"::qualifiers,[_,address]=>check (instructionStorageSpace qualifiers) address
      | "mbarrier"::operation::qualifiers,_=>
          let space:=instructionStorageSpace qualifiers
          match operation,operands with
          | "init",address::_ | "inval",address::_ | "expect_tx",address::_
          | "complete_tx",address::_=>check space address
          | "arrive",_::address::_ | "arrive_drop",_::address::_
          | "test_wait",_::address::_ | "try_wait",_::address::_=>check space address
          | _,_=>pure ()
      | "cp"::"async"::"bulk"::"tensor"::_,destination::source::barrier::_=>do
          let destinationSpace:=if tokens.contains "shared::cluster" then .sharedCluster else .sharedCTA
          check destinationSpace destination
          check destinationSpace barrier
          match source with
          | .address [map,_]=>check .generic (.address [map])
          | _=>pure ()
      | "cp"::"async"::"bulk"::qualifiers,destination::source::_size::extra=>do
          let spaces:=qualifiers.filterMap fun token=>match token with
            | "global"=>some AddressSpace.global
            | "shared::cta"=>some .sharedCTA
            | "shared::cluster"=>some .sharedCluster
            | _=>none
          match spaces with
          | [destinationSpace,sourceSpace]=>do
              check destinationSpace destination
              check sourceSpace source
              if !qualifiers.contains "bulk_group" then
                if let some barrier:=extra.head? then
                  check (if destinationSpace=.sharedCTA then .sharedCTA else .sharedCluster) barrier
          | _=>pure ()
      | "cp"::"async"::"mbarrier"::qualifiers,[address]=>
          check (instructionStorageSpace qualifiers) address
      | "cp"::"async"::_,destination::source::_=>do
          check .sharedCTA destination
          check .global source
      | ["fence","proxy","tensormap::generic","acquire",_],[address,_]=>check .global address
      | _,_=>pure ()
  | _=>pure ()

/-- Validate every supplied relocation against a real parameter or declared
shared/local object. Extra, missing parameter, and ambiguous relocations cannot
silently change which source symbol an operand names. Runtime pointer metadata
and fixed storage extents are checked by the connected source launch adapter. -/
def decodeSourceEntryABI (header : PTXModuleHeader) (globals : List StorageDecl)
    (entry : PTX.Syntax.Function) (symbols : List AddressSymbol) : M SourceEntryABI:=do
  let launch←decodeEntryLaunchConstraints entry
  let parameters←parameterDeclarations entry.header
  let body←indexFlatEntryBody entry.body
  let globals:=globals++body.storage
  unless ((parameters.map ParameterDecl.name)++(globals.map StorageDecl.name)).Nodup do
    throw "parameter and storage names overlap"
  -- Body-only decoding has no declaration-kind certificate. Whole-entry
  -- admission must distinguish an entry parameter from a declared storage
  -- symbol even if both relocations happen to have the same numeric value.
  let classes←registerClasses body.declarations
  let declared←declaredRegisterClasses body.declarations
  body.instructions.forM (validateOrdinaryMemoryRegisterTypes declared)
  body.instructions.forM (validateScalarInstructionRegisterTypes declared)
  body.instructions.forM (validateMemoryOperandRegisterTypes declared)
  body.instructions.forM (validateCollectiveRegisterTypes declared)
  body.instructions.forM (validateProtocolRegisterTypes declared)
  body.instructions.forM (validateNamedStorageInstruction parameters globals classes)
  body.instructions.forM fun statement=>do
    match statement with
    | .instruction _ opcode operands=>
      if (opcodeTokens opcode).head?=some "cvta" then
        match operands with
        | [_,source]=>
          let name:=match source with
            | .symbol name | .offset _ (.symbol name) _=>some name
            | _=>none
          if let some name:=name then
            if (regMatches classes 0 name.toList).isEmpty then
              let space←match opcodeTokens opcode with
                | ["cvta",space,_]=>pure space
                | _=>throw "generic-to-space cvta requires a declared register source"
              if space="param" ∨ space="param::entry" then
                unless parameters.any (fun parameter=>parameter.name==name) do
                  throw "cvta.param source symbol must name an actual entry parameter"
              else if space="shared" ∨ space="shared::cta" then
                unless globals.any (fun declaration=>declaration.name==name && declaration.space==.sharedCTA) do
                  throw "cvta.shared source symbol must name declared shared storage"
              else if space="local" then
                unless globals.any (fun declaration=>declaration.name==name && declaration.space==.local) do
                  throw "cvta.local source symbol must name declared entry-local storage"
              else if space="global" then
                unless globals.any (fun declaration=>declaration.name==name && declaration.space==.global) do
                  throw "cvta.global source symbol must name declared global storage"
              else if space="const" then
                unless globals.any (fun declaration=>declaration.name==name && declaration.space==.constant) do
                  throw "cvta.const source symbol must name declared constant storage"
              else
                throw "cvta storage symbol has no connected module declaration"
        | _=>pure ()
    | _=>pure ()
  let layout←parameterLayoutFromSymbols parameters symbols header.addressWidth
  globals.forM fun declaration=>do
    -- An unused storage declaration needs no address relocation.
    -- A named operand still fails body decoding if its relocation is absent.
    let some symbol:=symbols.find? (fun symbol=>symbol.name==declaration.name)
      | pure ()
    unless (symbol.width=32 ∨ symbol.width=64) ∧ symbol.value.toNat<2^symbol.width ∧
        symbol.value.toNat%declaration.alignment=0 do
      throw "storage relocation violates address width or declared alignment"
  symbols.forM fun symbol=>do
    unless parameters.any (fun p=>p.name==symbol.name) || globals.any (fun g=>g.name==symbol.name) do
      throw s!"undeclared source address relocation {symbol.name}"
  pure ⟨parameters,layout,globals,launch⟩

end PTX.Model.Source
