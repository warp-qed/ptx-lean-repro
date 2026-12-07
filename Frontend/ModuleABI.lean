import Frontend.LaunchDirectives
import Frontend.CollectiveRegisterTypes
import Frontend.ProtocolRegisterTypes
namespace PTX.Model.Source

structure ExternSharedDecl where
  name : String
  alignment : Nat
  deriving DecidableEq, Repr

/-- The dynamic shared declarations represented by the current launch
layouts. Other storage forms require their own layout/initializer semantics,
and cannot disappear from the module during source admission. -/
def decodeExternSharedDecl : List String → M ExternSharedDecl
  | [".extern",".shared",".align",alignment,".b8",name,"[","]"]=>do
      unless !name.isEmpty do throw "empty external shared symbol"
      pure ⟨name,←parameterAlignment alignment⟩
  | _=>throw "module storage declaration has no connected layout/initializer semantics"

def decodeModuleGlobals (globals : List (List String)) : M (List ExternSharedDecl):=do
  let declarations←globals.mapM decodeExternSharedDecl
  unless (declarations.map ExternSharedDecl.name).Nodup do throw "duplicate module storage symbol"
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
  globals : List ExternSharedDecl
  launch : SourceLaunchConstraints
  deriving DecidableEq, Repr

/-- Validate every supplied relocation against a real parameter or declared
external shared symbol. Extra/missing PARAMETER/ambiguous relocations cannot silently
change which source symbol an operand names. Resolved shared/global storage
and runtime pointer attributes still belong to launch-layout correspondence. -/
def decodeSourceEntryABI (header : PTXModuleHeader) (globals : List ExternSharedDecl)
    (entry : PTX.Syntax.Function) (symbols : List AddressSymbol) : M SourceEntryABI:=do
  let launch←decodeEntryLaunchConstraints entry
  let parameters←parameterDeclarations entry.header
  unless ((parameters.map ParameterDecl.name)++(globals.map ExternSharedDecl.name)).Nodup do
    throw "parameter and module storage names overlap"
  -- Body-only decoding has no declaration-kind certificate. Whole-entry
  -- admission must distinguish an entry parameter from an extern shared
  -- symbol even if both relocations happen to have the same numeric value.
  let body←indexFlatEntryBody entry.body
  let classes←registerClasses body.declarations
  let declared←declaredRegisterClasses body.declarations
  body.instructions.forM (validateOrdinaryMemoryRegisterTypes declared)
  body.instructions.forM (validateScalarInstructionRegisterTypes declared)
  body.instructions.forM (validateMemoryOperandRegisterTypes declared)
  body.instructions.forM (validateCollectiveRegisterTypes declared)
  body.instructions.forM (validateProtocolRegisterTypes declared)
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
                unless globals.any (fun declaration=>declaration.name==name) do
                  throw "cvta.shared source symbol must name declared shared storage"
              else
                throw "cvta storage symbol has no connected module declaration"
        | _=>pure ()
    | _=>pure ()
  let layout←parameterLayoutFromSymbols parameters symbols header.addressWidth
  globals.forM fun declaration=>do
    -- An unused external shared declaration needs no address relocation.
    -- A named operand still fails body decoding if its relocation is absent.
    let some symbol:=symbols.find? (fun symbol=>symbol.name==declaration.name)
      | pure ()
    unless (symbol.width=32 ∨ symbol.width=64) ∧ symbol.value.toNat<2^symbol.width ∧
        symbol.value.toNat%declaration.alignment=0 do
      throw "external shared relocation violates address width or declared alignment"
  symbols.forM fun symbol=>do
    unless parameters.any (fun p=>p.name==symbol.name) || globals.any (fun g=>g.name==symbol.name) do
      throw s!"undeclared source address relocation {symbol.name}"
  pure ⟨parameters,layout,globals,launch⟩

end PTX.Model.Source
