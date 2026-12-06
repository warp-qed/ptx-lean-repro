import Frontend.ModuleHeader
namespace PTX.Model.Source

structure SourceLaunchConstraints where
  requiredThreads : Option Dim3:=none
  maximumThreads : Option Dim3:=none
  deriving DecidableEq, Repr

def sourceDirectiveDimensions (arguments : List String) : M Dim3:=do
  let (x,y,z)←match arguments with
    | [x]=>pure (x,"1","1")
    | [x,",",y]=>pure (x,y,"1")
    | [x,",",y,",",z]=>pure (x,y,z)
    | _=>throw "launch dimensions require one, two or three integer arguments"
  let x←unsignedConstant 32 (.literal x)
  let y←unsignedConstant 32 (.literal y)
  let z←unsignedConstant 32 (.literal z)
  unless 0<x ∧ 0<y ∧ 0<z do throw "launch directive dimensions must be positive"
  pure ⟨x,y,z⟩

/-- PTX .reqntid fixes dimensions exactly; .maxntid limits the TOTAL thread
count, not each dimension independently. Other attributes are not dropped. -/
def decodeEntryLaunchSuffix : List String → M SourceLaunchConstraints
  | []=>pure {}
  | ".reqntid"::arguments=>do return ⟨some (←sourceDirectiveDimensions arguments),none⟩
  | ".maxntid"::arguments=>do return ⟨none,some (←sourceDirectiveDimensions arguments)⟩
  | _=>throw "entry launch attribute needs explicit source/launch semantics"

def decodeEntryLaunchConstraints (entry : PTX.Syntax.Function) : M SourceLaunchConstraints:=do
  let header←match entry.header with
    | ".visible"::rest=>pure rest
    | rest=>pure rest
  let ".entry"::name::"("::rest:=header | throw "unsupported entry linkage/header form"
  unless name=entry.name ∧ !name.isEmpty do throw "entry name does not match its header"
  let ")"::suffix:=rest.dropWhile (· != ")") | throw "unterminated entry parameter list"
  decodeEntryLaunchSuffix suffix

/-- Source launch restrictions only. General geometry validity, target
hardware limits and the runtime ABI/layout are separate obligations. -/
def SourceLaunchConstraints.compatible (constraints : SourceLaunchConstraints)
    (geometry : LaunchGeometry) : Prop:=
  (∀ required,constraints.requiredThreads=some required → geometry.blockDim=required) ∧
    (∀ maximum,constraints.maximumThreads=some maximum → geometry.blockDim.volume≤maximum.volume)

theorem source_launch_unrestricted (geometry : LaunchGeometry) :
    ({}:SourceLaunchConstraints).compatible geometry:=by
  constructor <;> intro dimensions found <;> cases found

end PTX.Model.Source
