-- SPDX-License-Identifier: Apache-2.0
import Frontend.Entry

/- Adapted lexical parameter helpers from mlc-ai/tx-verify Core/Source/Decode.lean
at 399dad554150824bb6e3784d8479808ff0c10e7b, SHA256
5e3bd5b0bd4575aee82ab514ab7a05b89ca8ff8de7aa16f5d281e077d5c6ab57.
Independent parameter records, scalar storage alignment, unified declaration
order and canonical byte-slot layout are added here. No upstream machine,
ISA-9.5 grammar or launch assumptions are imported. -/
namespace PTX.Model.Source

structure PointerAttribute where
  space : Option AddressSpace
  alignment : Nat
  deriving DecidableEq, Repr

structure ParameterDecl where
  name : String
  typeToken : String
  width : Nat
  count : Nat
  isArray : Bool
  storageAlignment : Nat
  pointer : Option PointerAttribute
  deriving DecidableEq, Repr

def ParameterDecl.bytes (parameter : ParameterDecl) : Nat :=
  parameter.width / 8 * parameter.count

def splitParameterTokens (separator : String) :
    List String → List String → List (List String)
  | [], acc => [acc.reverse]
  | token :: rest, acc =>
      if token = separator then acc.reverse :: splitParameterTokens separator rest []
      else splitParameterTokens separator rest (token :: acc)

def parameterDotWords : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | c :: rest, acc =>
      if c = '.' then acc.reverse :: parameterDotWords rest []
      else parameterDotWords rest (c :: acc)

def parameterAttributeWords (tokens : List String) : List (List Char ⊕ List Char) :=
  tokens.flatMap fun token => match token.toList with
    | '.' :: chars => (parameterDotWords chars []).map Sum.inl
    | chars => [Sum.inr chars]

def parameterPointerSpace : List Char → Option AddressSpace
  | ['c','o','n','s','t'] => some .constant
  | ['g','l','o','b','a','l'] => some .global
  | ['l','o','c','a','l'] => some .local
  | ['s','h','a','r','e','d'] => some .sharedCTA
  | _ => none

def parameterAlignment (text : String) : M Nat := do
  let (alignment,_) ← intLit text text.toList
  unless 0 < alignment ∧ alignment &&& (alignment-1) = 0 do
    throw "parameter alignment must be a nonzero power of two"
  pure alignment

def parameterPointer : List (List Char ⊕ List Char) → M PointerAttribute
  | .inl ['p','t','r'] :: rest => do
      let (space,rest) := match rest with
        | .inl name :: tail =>
            match parameterPointerSpace name with
            | some space => (some space,tail)
            | none => (none,rest)
        | _ => (none,rest)
      match rest with
      | [] => pure ⟨space,4⟩
      | [.inl ['a','l','i','g','n'],.inr alignment] =>
          return ⟨space,← parameterAlignment (String.ofList alignment)⟩
      | _ => throw "unsupported pointer parameter attributes"
  | _ => throw "pointer attribute must begin with .ptr"

def parameterElementWidth (type : String) : M Nat := do
  unless type.toList.head? = some '.' do throw "parameter type must begin with a dot"
  let some width := typeWidth (String.ofList (type.toList.drop 1))
    | throw s!"unsupported parameter type {type}"
  unless 0 < width ∧ width % 8 = 0 do throw "parameter type must be byte addressable"
  pure width

def parameterDeclCore (alignment : Option String) (type : String)
    (rest : List String) : M (List ParameterDecl) := do
  let width ← parameterElementWidth type
  let storageAlignment ← match alignment with
    | none => pure (width / 8)
    | some alignment => parameterAlignment alignment
  match rest with
  | [name,"[",count,"]"] =>
      let (count,_) ← intLit count count.toList
      unless 0 < count do throw "zero parameter array extent"
      pure [⟨name,type,width,count,true,storageAlignment,none⟩]
  | rest =>
      let (names,attributeTokens) ← match rest.reverse with
        | ">" :: count :: "<" :: bankPrefix :: attributes => do
            let (count,_) ← intLit count count.toList
            unless 0 < count do throw "zero parameter bank extent"
            pure ((RegClass.mk bankPrefix.toList count width).names,attributes.reverse)
        | name :: attributes => pure ([name],attributes.reverse)
        | [] => throw "missing parameter name"
      unless names.all (fun name => !name.isEmpty && name != ",") do
        throw "invalid parameter name"
      let pointer ←
        if attributeTokens.isEmpty then pure none
        else
          unless width = 32 ∨ width = 64 do throw "pointer parameter must have width 32 or 64"
          pure (some (← parameterPointer (parameterAttributeWords attributeTokens)))
      pure (names.map fun name => ⟨name,type,width,1,false,storageAlignment,pointer⟩)

def parameterDeclaration : List String → M (List ParameterDecl)
  | ".param" :: ".align" :: alignment :: type :: rest =>
      parameterDeclCore (some alignment) type rest
  | ".param" :: type :: rest => parameterDeclCore none type rest
  | _ => throw "parameter declaration must begin with .param"

def ParameterDecl.valid (parameter : ParameterDecl) : Bool :=
  (parameterElementWidth parameter.typeToken).toOption == some parameter.width &&
  !parameter.name.isEmpty && decide (0 < parameter.count) &&
  decide (0 < parameter.storageAlignment &&
    parameter.storageAlignment &&& (parameter.storageAlignment-1) = 0) &&
  (if parameter.isArray then parameter.pointer.isNone else parameter.count == 1) &&
  match parameter.pointer with
  | none => true
  | some pointer =>
      decide (parameter.width = 32 ∨ parameter.width = 64) &&
      decide (0 < pointer.alignment && pointer.alignment &&& (pointer.alignment-1) = 0) &&
      match pointer.space with
      | none | some .constant | some .global | some .local | some .sharedCTA => true
      | _ => false

def parameterDeclarations (header : List String) : M (List ParameterDecl) := do
  unless header.contains ".entry" ∧ !header.contains ".func" do
    throw "kernel parameter decoder requires an entry header"
  let rest := header.dropWhile (· != "(")
  let "(" :: rest := rest | throw "entry has no parameter list"
  let inner := rest.takeWhile (· != ")")
  unless inner.length < rest.length do throw "unterminated entry parameter list"
  let parts := if inner.isEmpty then [] else splitParameterTokens "," inner []
  let declarations ← parts.foldlM (fun acc tokens => do
    return acc ++ (← parameterDeclaration tokens)) []
  unless (declarations.map ParameterDecl.name).Nodup do throw "duplicate parameter name"
  unless declarations.all ParameterDecl.valid do throw "invalid parameter declaration metadata"
  pure declarations

/-- Canonical abstract parameter slots, not a claim about the driver's binary
parameter-buffer offsets. An external ABI/address correspondence must justify
the concrete launch's mapping, especially address-taking/generic views. -/
structure ParameterSlot where
  declaration : ParameterDecl
  offset : Nat
  deriving DecidableEq, Repr

structure ParameterLayout where
  slots : List ParameterSlot
  bytes : Nat
  alignment : Nat
  deriving DecidableEq, Repr

def parameterAlignUp (bytes alignment : Nat) : Nat :=
  (bytes + alignment-1) / alignment * alignment

def canonicalParameterLayout (declarations : List ParameterDecl) (addressWidth : AddressWidth) :
    M ParameterLayout := do
  unless (declarations.map ParameterDecl.name).Nodup do throw "duplicate parameter name"
  let (slots,bytes,alignment) ← declarations.foldlM
    (fun (slots,bytes,maxAlignment) declaration => do
      unless declaration.valid do
        throw "invalid parameter declaration metadata"
      unless 0 < declaration.bytes ∧ 0 < declaration.storageAlignment ∧
          declaration.storageAlignment &&& (declaration.storageAlignment-1) = 0 do
        throw "invalid parameter storage size/alignment"
      let offset := parameterAlignUp bytes declaration.storageAlignment
      unless offset + declaration.bytes ≤ 2^addressWidth.bits do
        throw "parameter layout overflows its address width"
      pure (slots ++ [⟨declaration,offset⟩],offset+declaration.bytes,
        max maxAlignment declaration.storageAlignment)) ([],0,1)
  let padded := parameterAlignUp bytes alignment
  unless padded ≤ 2^addressWidth.bits do throw "parameter layout padding overflows"
  pure ⟨slots,padded,alignment⟩

/-- Any alignment-respecting disjoint placement is permitted. Canonical
packing above is only one witness; correctness must not assume it is the
driver's unique layout. No payload, oracle result or postcondition is checked. -/
def ParameterLayout.validFor (layout : ParameterLayout)
    (declarations : List ParameterDecl) (width : AddressWidth) : Bool :=
  layout.slots.map ParameterSlot.declaration == declarations &&
  decide (declarations.map ParameterDecl.name).Nodup &&
  declarations.all ParameterDecl.valid &&
  decide (layout.bytes ≤ 2^width.bits) &&
  decide (0 < layout.alignment && layout.alignment &&& (layout.alignment-1) = 0) &&
  layout.slots.all (fun slot =>
    decide (layout.alignment % slot.declaration.storageAlignment = 0 &&
      slot.offset % slot.declaration.storageAlignment = 0 &&
      slot.offset + slot.declaration.bytes ≤ layout.bytes &&
      slot.offset + slot.declaration.bytes ≤ 2^width.bits)) &&
  layout.slots.all (fun first => layout.slots.all (fun last =>
    first.declaration.name == last.declaration.name ||
    decide (first.offset + first.declaration.bytes ≤ last.offset ∨
      last.offset + last.declaration.bytes ≤ first.offset)))

/-- Addresses for explicit .param accesses only. They must not be reused as
generic parameter addresses or substituted for the parameter's stored value. -/
def ParameterLayout.explicitParamSymbols (layout : ParameterLayout)
    (width : AddressWidth) : List AddressSymbol :=
  layout.slots.map fun slot =>
    ⟨slot.declaration.name,width.bits,BitVec.ofNat 64 slot.offset⟩

end PTX.Model.Source
