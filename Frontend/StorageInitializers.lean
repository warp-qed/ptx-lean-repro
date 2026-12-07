import Frontend.Scalar
import Frontend.RealLiteral

namespace PTX.Model.Source

/-- Finite source floats stay rational until module loading. They become
the same symbolic real fragments as ordinary exact-real memory values;
this introduces no runtime integer/float bit reinterpretation. -/
inductive StorageInitializerByte where
  | bits (value : BitVec 8)
  | real (format : FloatFormat) (value : ℚ) (index : Fin format.bytes)
  deriving DecidableEq, Repr

noncomputable def StorageInitializerByte.symbolic : StorageInitializerByte → SymbolicByte
  | .bits value=>.bits value
  | .real format value index=>realBytes format (value:ℝ) index

/-- Sparse explicit bytes; unassigned bytes in a defined object are zero.
External objects carry no initialization. -/
structure StorageInitialization where
  explicitBytes : List (Nat × StorageInitializerByte)
  deriving DecidableEq, Repr

def StorageInitialization.byte (initialization : StorageInitialization) (offset : Nat) : StorageInitializerByte :=
  ((initialization.explicitBytes.find? (fun item=>item.1==offset)).map Prod.snd).getD (.bits 0)

inductive StorageInitializerTree where
  | atom (text : String)
  | aggregate (items : List StorageInitializerTree)
  deriving Repr

mutual
def storageInitializerTree (fuel : Nat) (tokens : List String) :
    M (StorageInitializerTree × List String) := do
  match fuel,tokens with
  | 0,_=>throw "initializer syntax exceeds its token bound"
  | n+1,"{"::rest=>
      let (items,rest)←storageInitializerItems n rest
      pure (.aggregate items,rest)
  | _+1,"-"::value::rest=>pure (.atom ("-"++value),rest)
  | _+1,"+"::value::rest=>pure (.atom value,rest)
  | _+1,value::rest=>
      unless value != "}" ∧ value != "," do throw "initializer value expected"
      pure (.atom value,rest)
  | _,[]=>throw "missing initializer value"

def storageInitializerItems (fuel : Nat) (tokens : List String) :
    M (List StorageInitializerTree × List String) := do
  match fuel,tokens with
  | 0,_=>throw "initializer syntax exceeds its token bound"
  | _+1,"}"::rest=>pure ([],rest)
  | n+1,_=>
      let (item,rest)←storageInitializerTree n tokens
      match rest with
      | "}"::rest=>pure ([item],rest)
      | ","::"}"::rest=>pure ([item],rest)
      | ","::rest=>
          let (items,rest)←storageInitializerItems n rest
          pure (item::items,rest)
      | _=>throw "initializer aggregate requires a comma or closing brace"
end

def parseStorageInitializer (tokens : List String) : M StorageInitializerTree := do
  let (tree,rest)←storageInitializerTree (4*tokens.length+1) tokens
  unless rest.isEmpty do throw "unsupported initializer expression or trailing tokens"
  pure tree

def storageFixedDimensions : List String → M (List Nat)
  | []=>pure []
  | "["::count::"]"::rest=>do
      let (size,_)←intLit count count.toList
      unless 0<size do throw "storage array extent must be positive"
      pure (size::(←storageFixedDimensions rest))
  | _=>throw "unsupported storage dimension expression"

def storageDimensions (extent : List String) (initializer : Option StorageInitializerTree) : M (List Nat) := do
  match extent with
  | "["::"]"::rest=>
      let some (.aggregate items):=initializer
        | throw "unsized defined array requires an aggregate initializer"
      unless !items.isEmpty do throw "inferred array extent must be positive"
      pure (items.length::(←storageFixedDimensions rest))
  | _=>storageFixedDimensions extent

/-- Integer/bit literals and exact finite hexadecimal f32/f64 literals.
Decimal floating conversion and symbol/address expressions remain explicit
errors. Explicit half initializers are not a PTX declaration form. -/
def storageInitializerScalar (type : String) (bytes : Nat) (text : String) :
    M (List StorageInitializerByte) := do
  let kind←sourceScalarType (String.ofList (type.toList.drop 1))
  match kind with
  | .float .f16=>throw "explicit f16 storage initializer is not a PTX form"
  | .float format=>
      let value←if text="0" ∨ text="-0" ∨ text="+0" then pure (0:ℚ)
        else hexadecimalRealLiteral format text
      pure ((List.finRange format.bytes).map (fun index=>.real format value index))
  | .raw _ | .unsigned _ | .signed _=>
      let value←match ←literal text with
        | .integer value=>pure value
        | _=>throw "integer/bit storage initializer requires an integer literal"
      unless -(2^(8*bytes-1) : Int)≤value ∧ value<(2^(8*bytes) : Nat) do
        throw "initializer integer is outside the connected component width"
      let value:=BitVec.ofInt (8*bytes) value
      pure ((List.range bytes).map fun index=>
        StorageInitializerByte.bits (BitVec.ofNat 8 (value.toNat/2^(8*index))))
  | _=>throw "initializer requires a byte-addressable fundamental type"

/-- Shape-directed padding: an omitted inner-row element stays within that
row rather than shifting the next row's initializer to an earlier byte. -/
def encodeStorageInitializer (type : String) (bytes : Nat) :
    List Nat → StorageInitializerTree → Nat → M (List (Nat × StorageInitializerByte))
  | [],.atom text,base=>do
      let values←storageInitializerScalar type bytes text
      pure ((values.zipIdx).map fun (value,index)=>(base+index,value))
  | count::dimensions,.aggregate items,base=>do
      unless items.length≤count do throw "too many storage initializer elements"
      let stride:=bytes*dimensions.prod
      let pieces←(items.zipIdx).mapM fun (item,index)=>
        encodeStorageInitializer type bytes dimensions item (base+index*stride)
      pure pieces.flatten
  | _,_,_=>throw "storage initializer nesting disagrees with its declared shape"

end PTX.Model.Source
