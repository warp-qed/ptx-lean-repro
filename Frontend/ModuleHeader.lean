import Frontend.Parameters
namespace PTX.Model.Source

/-- Source metadata, not a runtime hardware placement or launch assumption. -/
structure PTXVersion where
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

def PTXVersion.rank (version : PTXVersion) : Nat:=10*version.major+version.minor

/-- Published language versions in pinned ISA9.4, Release History table71.
An unreleased minor version is not accepted merely because it is <9.4. -/
def publishedPTXVersion (major minor : Nat) : Bool:=
  match major with
  | 1=>decide (minor≤5) | 2=>decide (minor≤3) | 3=>decide (minor≤2) | 4=>decide (minor≤3) | 5=>minor==0
  | 6=>decide (minor≤5) | 7=>decide (minor≤8) | 8=>decide (minor≤8) | 9=>decide (minor≤4) | _=>false

def decodePTXVersion (text : String) : M PTXVersion:=do
  let [major,'.',minor]:=text.toList | throw "PTX version must contain single-digit major.minor within ISA9.4"
  unless major.isDigit ∧ minor.isDigit do throw "invalid PTX version digits"
  let major:=major.toNat-'0'.toNat
  let minor:=minor.toNat-'0'.toNat
  unless publishedPTXVersion major minor do
    throw "source version is outside the pinned PTX ISA 9.4 reference"
  pure ⟨major,minor⟩

inductive PTXTargetKind where
  | baseline | architecture | family
  deriving DecidableEq, Repr

structure PTXTarget where
  spelling : String
  sm : Nat
  kind : PTXTargetKind
  minimumVersion : PTXVersion
  deriving DecidableEq, Repr

/-- PTX ISA 9.4, section11.1.2. Architecture-specific and family-specific
names are retained as distinct capabilities; no numeric >= test turns a
future target into sm_90a. Old renamed sm_101 spellings remain explicit. -/
def ptxTargetSpecs : List (Nat × PTXTargetKind × PTXVersion):=
  [(10,.baseline,⟨1,0⟩),(11,.baseline,⟨1,0⟩),(12,.baseline,⟨1,2⟩),(13,.baseline,⟨1,2⟩),
   (20,.baseline,⟨2,0⟩),(30,.baseline,⟨3,0⟩),(32,.baseline,⟨4,0⟩),(35,.baseline,⟨3,1⟩),
   (37,.baseline,⟨4,1⟩),(50,.baseline,⟨4,0⟩),(52,.baseline,⟨4,1⟩),(53,.baseline,⟨4,2⟩),
   (60,.baseline,⟨5,0⟩),(61,.baseline,⟨5,0⟩),(62,.baseline,⟨5,0⟩),
   (70,.baseline,⟨6,0⟩),(72,.baseline,⟨6,1⟩),(75,.baseline,⟨6,3⟩),
   (80,.baseline,⟨7,0⟩),(86,.baseline,⟨7,1⟩),(87,.baseline,⟨7,4⟩),
   (88,.baseline,⟨9,0⟩),(89,.baseline,⟨7,8⟩),(90,.baseline,⟨7,8⟩),(90,.architecture,⟨8,0⟩),
   (100,.baseline,⟨8,6⟩),(100,.architecture,⟨8,6⟩),(100,.family,⟨8,8⟩),
   (101,.baseline,⟨8,6⟩),(101,.architecture,⟨8,6⟩),(101,.family,⟨8,8⟩),
   (103,.baseline,⟨8,8⟩),(103,.architecture,⟨8,8⟩),(103,.family,⟨8,8⟩),
   (107,.baseline,⟨9,4⟩),(107,.architecture,⟨9,4⟩),(107,.family,⟨9,4⟩),
   (110,.baseline,⟨9,0⟩),(110,.architecture,⟨9,0⟩),(110,.family,⟨9,0⟩),
   (120,.baseline,⟨8,7⟩),(120,.architecture,⟨8,7⟩),(120,.family,⟨8,8⟩),
   (121,.baseline,⟨8,8⟩),(121,.architecture,⟨8,8⟩),(121,.family,⟨8,8⟩)]

def PTXTargetKind.suffix : PTXTargetKind → String
  | .baseline=>"" | .architecture=>"a" | .family=>"f"

def decodePTXTarget (version : PTXVersion) (text : String) : M PTXTarget:=do
  let some spec:=ptxTargetSpecs.find? (fun (sm,kind,_)=>
    text=="sm_"++toString sm++kind.suffix || text=="compute_"++toString sm++kind.suffix)
    | throw "unknown target architecture in the pinned PTX ISA 9.4 reference"
  unless spec.2.2.rank≤version.rank do throw "target architecture requires a newer PTX version"
  if spec.1=101 ∧ 90≤version.rank then
    throw "sm_101 targets were renamed sm_110 in PTX9.0"
  pure ⟨text,spec.1,spec.2.1,spec.2.2⟩

structure PTXModuleHeader where
  version : PTXVersion
  target : PTXTarget
  addressWidth : AddressWidth
  textureMode : Option String
  deriving DecidableEq, Repr

def decodeTargetOptions : List String → M (Option String)
  | []=>pure none
  | [",",mode]=>
      if mode="texmode_unified" ∨ mode="texmode_independent" then pure (some mode)
      else throw "unsupported target option (debug and map_f64_to_f32 need explicit semantics)"
  | _=>throw "unsupported or duplicate target platform options"

/-- Explicit supported module-header pass. Missing headers, duplicates,
multiple changing targets and unimplemented directives fail; none is silently
ignored. Full source admission additionally checks globals, ABI and EACH
instruction's version/target features. This pass alone is not that claim. -/
def decodeModuleHeader (directives : List (List String)) : M PTXModuleHeader:=do
  let [[".version",version],targetTokens,[".address_size",width]]:=directives
    | throw "expected one .version, one .target, and one explicit .address_size, in source order"
  let ".target"::target::options:=targetTokens | throw "missing module target architecture"
  let version←decodePTXVersion version
  let target←decodePTXTarget version target
  let textureMode←decodeTargetOptions options
  let width←match width with
    | "32"=>pure AddressWidth.b32
    | "64"=>pure AddressWidth.b64
    | _=>throw "PTX address_size must be 32 or 64"
  pure ⟨version,target,width,textureMode⟩

end PTX.Model.Source
