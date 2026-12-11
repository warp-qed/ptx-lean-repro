import Common.PTX.Base.Layouts.TensorMap
namespace PTX.Model.Source

/-- CUDA13.4.2 cuTensorMapEncodeTiled arguments for the represented2D subset.
These are API values,not the opaque128byte result or its binary layout. -/
structure TensorMapTiled2DArguments where
  dataType : BitVec 32
  rank : BitVec 32
  globalAddress : BitVec 64
  globalDim : Fin 2 → BitVec 64
  globalStride : BitVec 64
  boxDim : Fin 2 → BitVec 32
  elementStride : Fin 2 → BitVec 32
  interleave : BitVec 32
  swizzle : BitVec 32
  l2Promotion : BitVec 32
  oobFill : BitVec 32

/-- Driver API enum codes differ from the PTX tensormap.replace enum. -/
def decodeTensorMapDriverElement (code : BitVec 32) : Option TensorElementType :=
  match code.toNat with
  | 0=>some .u8 | 1=>some .u16 | 2=>some .u32 | 3=>some .s32
  | 4=>some .u64 | 5=>some .s64 | 6=>some .f16 | 7=>some .f32
  | 8=>some .f64 | 9=>some .bf16 | 10=>some .f32ftz
  | 11=>some .tf32 | 12=>some .tf32ftz | _=>none

def decodeTensorMapDriverSwizzle (code : BitVec 32) : Option Swizzle16Mode :=
  match code.toNat with
  | 0=>some .none | 1=>some .b32 | 2=>some .b64 | 3=>some .b128 | _=>none

namespace TensorMapTiled2DArguments

/-- Reject unrepresented ranks,interleave,OOB-NaN and conversion formats.
The first element stride is checked as an API argument,then ignored for the
noninterleaved dimension0 as required. L2 promotion is a checked cache hint. -/
def checkedHeader (args : TensorMapTiled2DArguments) : Except String (TensorElementType × Swizzle16Mode) := do
  if args.rank ≠ 2#32 then throw "tensor-map argument bridge requires rank2"
  if args.interleave ≠ 0#32 then throw "interleaved tensor-map arguments are unsupported"
  if args.oobFill ≠ 0#32 then throw "nonzero tensor-map OOB fill is unsupported"
  if args.l2Promotion.toNat>3 then throw "invalid tensor-map L2 promotion"
  if args.elementStride 0==0 || (args.elementStride 0).toNat>8 then
    throw "tensor-map dimension0 element stride is outside1..8"
  let element←match decodeTensorMapDriverElement args.dataType with
    | some element=>pure element | none=>throw "unrepresented tensor-map element code"
  if !element.transportSupported then throw "tensor-map element conversion is unsupported"
  let mode←match decodeTensorMapDriverSwizzle args.swizzle with
    | some mode=>pure mode | none=>throw "unrepresented tensor-map swizzle code"
  return (element,mode)

def candidate (args : TensorMapTiled2DArguments) (element : TensorElementType) (mode : Swizzle16Mode) : TensorMap2D :=
  { element:=element,base:=args.globalAddress,width:=(args.globalDim 0).toNat,height:=(args.globalDim 1).toNat,
    pitch:=args.globalStride.toNat,boxWidth:=(args.boxDim 0).toNat,boxHeight:=(args.boxDim 1).toNat,
    stepY:=(args.elementStride 1).toNat,swizzle:=mode }

/-- Produce the existing semantic map only after all represented API fields
and the original TensorMap2D.valid conditions pass. No CUDA call is claimed. -/
def lower (args : TensorMapTiled2DArguments) : Except String TensorMap2D :=
  match args.checkedHeader with
  | .error reason=>.error reason
  | .ok (element,mode)=>
    let map:=args.candidate element mode
    if map.valid then .ok map else .error "invalid tiled2D tensor-map dimensions or alignment"

theorem lower_valid (args : TensorMapTiled2DArguments) (map : TensorMap2D)
    (success : args.lower=.ok map) : map.valid := by
  cases header : args.checkedHeader with
  | error reason=>simp [lower,header] at success
  | ok fields=>
    rcases fields with ⟨element,mode⟩
    simp only [lower,header] at success
    split at success
    · rename_i valid
      cases success
      exact valid
    · cases success

theorem rank_rejected (args : TensorMapTiled2DArguments) (different : args.rank≠2#32) :
    args.lower=.error "tensor-map argument bridge requires rank2" := by
  simp [lower,checkedHeader,different,bind,Except.bind] <;> rfl

end TensorMapTiled2DArguments
end PTX.Model.Source
