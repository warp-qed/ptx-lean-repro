import Common.Proof
import Frontend.Parameters
import cutlass.Bug0007CtaReduce.BuggyPtx
import cutlass.Bug0007CtaReduce.FixedPtx

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
open scoped BigOperators

abbrev Tid := Fin 64

inductive Buffer where
  | in0 | in1 | out0 | out1
  deriving DecidableEq, Repr

def Buffer.ofFin : Fin 4 → Buffer
  | ⟨0, _⟩ => .in0
  | ⟨1, _⟩ => .in1
  | ⟨2, _⟩ => .out0
  | ⟨3, _⟩ => .out1

structure Params where
  in0 : Nat
  in1 : Nat
  out0 : Nat
  out1 : Nat
  deriving DecidableEq, Repr

def Params.base (p : Params) : Buffer → Nat
  | .in0 => p.in0
  | .in1 => p.in1
  | .out0 => p.out0
  | .out1 => p.out1

def Buffer.alloc : Buffer → Nat
  | .in0 => 0
  | .in1 => 1
  | .out0 => 2
  | .out1 => 3

@[simp] theorem Buffer.ofFin_alloc (i : Fin 4) : (Buffer.ofFin i).alloc = i.val := by
  fin_cases i <;> rfl

def geometry : LaunchGeometry := ⟨⟨0, 0⟩, ⟨1, 1, 1⟩, ⟨64, 1, 1⟩, ⟨1, 1, 1⟩⟩

def coord (t : Tid) : ThreadCoord geometry :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    ⟨t, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

def thread (t : Tid) : ThreadId := geometry.threadId (coord t)

def cta0 : CTAId := ⟨⟨0, 0, 0⟩, 0⟩

def scratchSymbol : String := "_ZZ21cta_reduce_sum_2roundE7scratch"

def addressSymbols : List PTX.Model.Source.AddressSymbol :=
  [ ⟨"cta_reduce_sum_2round_param_0", 64, 0⟩
  , ⟨"cta_reduce_sum_2round_param_1", 64, 8⟩
  , ⟨"cta_reduce_sum_2round_param_2", 64, 16⟩
  , ⟨"cta_reduce_sum_2round_param_3", 64, 24⟩
  , ⟨scratchSymbol, 32, 0⟩ ]

noncomputable def buggyProgram : List Instruction :=
[
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 115, ⟨.immediate (.bits 64 0), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 112, ⟨.immediate (.bits 64 8), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 113, ⟨.immediate (.bits 64 16), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 114, ⟨.immediate (.bits 64 24), 0⟩⟩⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 116, .register 115⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 54 (.special .tidX))⟩,
  ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ 111 (.register 54))⟩,
  ⟨none, .scalar (.product .wide false .w32 117 (.register 54) (.immediate (.bits 32 4)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 118 (.register 116) (.register 117))⟩,
  ⟨none, .load ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, 20, ⟨.register 118, 0⟩⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 55 (.register 20))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 56 (.immediate (.bits 32 31)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 57 (.immediate (.bits 32 16)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 58 (.immediate (.bits 32 (BitVec.ofInt 32 (-1)))))⟩,
  ⟨none, .shuffle ⟨.butterfly, 59, some 1, .register 55, .register 57, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 21 (.register 59))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 22 (.register 20) (.register 21))⟩,
  ⟨none, .scalar (.move (.raw .w32) 60 (.register 22))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 61 (.immediate (.bits 32 8)))⟩,
  ⟨none, .shuffle ⟨.butterfly, 62, some 2, .register 60, .register 61, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 23 (.register 62))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 24 (.register 22) (.register 23))⟩,
  ⟨none, .scalar (.move (.raw .w32) 63 (.register 24))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 64 (.immediate (.bits 32 4)))⟩,
  ⟨none, .shuffle ⟨.butterfly, 65, some 3, .register 63, .register 64, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 25 (.register 65))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 26 (.register 24) (.register 25))⟩,
  ⟨none, .scalar (.move (.raw .w32) 66 (.register 26))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 67 (.immediate (.bits 32 2)))⟩,
  ⟨none, .shuffle ⟨.butterfly, 68, some 4, .register 66, .register 67, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 27 (.register 68))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 28 (.register 26) (.register 27))⟩,
  ⟨none, .scalar (.move (.raw .w32) 69 (.register 28))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 70 (.immediate (.bits 32 1)))⟩,
  ⟨none, .shuffle ⟨.butterfly, 71, some 5, .register 69, .register 70, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 29 (.register 71))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 18 (.register 28) (.register 29))⟩,
  ⟨none, .scalar (.integerBinary .bitAnd false .w32 53 (.register 54) (.immediate (.bits 32 31)))⟩,
  ⟨none, .scalar (.compare .ne (.signed .w32) 6 none (.register 53) (.immediate (.bits 32 0)) none)⟩,
  ⟨(some ⟨6, false⟩), .scalar (.branch 45)⟩,
  ⟨none, .scalar (.shift false false .w32 73 (.register 54) (.immediate (.bits 32 3)))⟩,
  ⟨none, .scalar (.integerBinary .bitAnd false .w32 74 (.register 73) (.immediate (.bits 32 536870908)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 75 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 76 (.register 75) (.register 74))⟩,
  ⟨none, .store ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, .register 18, ⟨.register 76, 0⟩⟩⟩,
  ⟨none, .scalar (.compare .eq (.signed .w32) 8 none (.register 53) (.immediate (.bits 32 0)) none)⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 79 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 78 (.immediate (.bits 32 64)))⟩,
  ⟨none, .barrier ⟨.sync, .register 70, some (.register 78), true⟩⟩,
  ⟨none, .load ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, 30, ⟨.immediate (.bits 32 0), 4⟩⟩⟩,
  ⟨none, .load ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, 31, ⟨.immediate (.bits 32 0), 0⟩⟩⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 32 (.register 31) (.register 30))⟩,
  ⟨none, .scalar (.select (.float .f32) 33 (.register 32) (.register 31) ⟨8, false⟩)⟩,
  ⟨none, .scalar (.move (.raw .w32) 81 (.register 33))⟩,
  ⟨none, .shuffle ⟨.index, 84, some 9, .register 81, .register 79, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 34 (.register 84))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 35 (.register 34) (.immediate (.real .f32 0)))⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 119, .register 113⟩⟩,
  ⟨none, .scalar (.shift true false .w64 120 (.register 111) (.immediate (.bits 32 2)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 121 (.register 119) (.register 120))⟩,
  ⟨none, .store ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, .register 35, ⟨.register 121, 0⟩⟩⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 122, .register 112⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 123 (.register 122) (.register 120))⟩,
  ⟨none, .load ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, 36, ⟨.register 123, 0⟩⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 85 (.register 36))⟩,
  ⟨none, .shuffle ⟨.butterfly, 87, some 10, .register 85, .register 57, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 37 (.register 87))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 38 (.register 36) (.register 37))⟩,
  ⟨none, .scalar (.move (.raw .w32) 88 (.register 38))⟩,
  ⟨none, .shuffle ⟨.butterfly, 90, some 11, .register 88, .register 61, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 39 (.register 90))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 40 (.register 38) (.register 39))⟩,
  ⟨none, .scalar (.move (.raw .w32) 91 (.register 40))⟩,
  ⟨none, .shuffle ⟨.butterfly, 92, some 12, .register 91, .register 64, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 41 (.register 92))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 42 (.register 40) (.register 41))⟩,
  ⟨none, .scalar (.move (.raw .w32) 93 (.register 42))⟩,
  ⟨none, .shuffle ⟨.butterfly, 95, some 13, .register 93, .register 67, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 43 (.register 95))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 44 (.register 42) (.register 43))⟩,
  ⟨none, .scalar (.move (.raw .w32) 96 (.register 44))⟩,
  ⟨none, .shuffle ⟨.butterfly, 97, some 14, .register 96, .register 70, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 45 (.register 97))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 19 (.register 44) (.register 45))⟩,
  ⟨(some ⟨6, false⟩), .scalar (.branch 90)⟩,
  ⟨none, .scalar (.shift false false .w32 99 (.register 54) (.immediate (.bits 32 3)))⟩,
  ⟨none, .scalar (.integerBinary .bitAnd false .w32 100 (.register 99) (.immediate (.bits 32 536870908)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 101 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 102 (.register 101) (.register 100))⟩,
  ⟨none, .store ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, .register 19, ⟨.register 102, 0⟩⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 103 (.immediate (.bits 32 1)))⟩,
  ⟨none, .barrier ⟨.sync, .register 103, some (.register 78), true⟩⟩,
  ⟨none, .load ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, 46, ⟨.immediate (.bits 32 0), 4⟩⟩⟩,
  ⟨none, .load ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, 47, ⟨.immediate (.bits 32 0), 0⟩⟩⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 48 (.register 47) (.register 46))⟩,
  ⟨none, .scalar (.select (.float .f32) 49 (.register 48) (.register 47) ⟨8, false⟩)⟩,
  ⟨none, .scalar (.move (.raw .w32) 106 (.register 49))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 107 (.immediate (.bits 32 31)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 108 (.immediate (.bits 32 (BitVec.ofInt 32 (-1)))))⟩,
  ⟨none, .shuffle ⟨.index, 109, some 16, .register 106, .register 79, .register 107, .register 108⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 50 (.register 109))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 51 (.register 50) (.immediate (.real .f32 0)))⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 124, .register 114⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 126 (.register 124) (.register 120))⟩,
  ⟨none, .store ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, .register 51, ⟨.register 126, 0⟩⟩⟩,
  ⟨none, .scalar .exit⟩
]

noncomputable def fixedProgram : List Instruction :=
[
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 119, ⟨.immediate (.bits 64 0), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 116, ⟨.immediate (.bits 64 8), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 117, ⟨.immediate (.bits 64 16), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 118, ⟨.immediate (.bits 64 24), 0⟩⟩⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 120, .register 119⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 54 (.special .tidX))⟩,
  ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ 115 (.register 54))⟩,
  ⟨none, .scalar (.product .wide false .w32 121 (.register 54) (.immediate (.bits 32 4)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 122 (.register 120) (.register 121))⟩,
  ⟨none, .load ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, 20, ⟨.register 122, 0⟩⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 55 (.register 20))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 56 (.immediate (.bits 32 31)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 57 (.immediate (.bits 32 16)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 58 (.immediate (.bits 32 (BitVec.ofInt 32 (-1)))))⟩,
  ⟨none, .shuffle ⟨.butterfly, 59, some 1, .register 55, .register 57, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 21 (.register 59))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 22 (.register 20) (.register 21))⟩,
  ⟨none, .scalar (.move (.raw .w32) 60 (.register 22))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 61 (.immediate (.bits 32 8)))⟩,
  ⟨none, .shuffle ⟨.butterfly, 62, some 2, .register 60, .register 61, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 23 (.register 62))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 24 (.register 22) (.register 23))⟩,
  ⟨none, .scalar (.move (.raw .w32) 63 (.register 24))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 64 (.immediate (.bits 32 4)))⟩,
  ⟨none, .shuffle ⟨.butterfly, 65, some 3, .register 63, .register 64, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 25 (.register 65))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 26 (.register 24) (.register 25))⟩,
  ⟨none, .scalar (.move (.raw .w32) 66 (.register 26))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 67 (.immediate (.bits 32 2)))⟩,
  ⟨none, .shuffle ⟨.butterfly, 68, some 4, .register 66, .register 67, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 27 (.register 68))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 28 (.register 26) (.register 27))⟩,
  ⟨none, .scalar (.move (.raw .w32) 69 (.register 28))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 70 (.immediate (.bits 32 1)))⟩,
  ⟨none, .shuffle ⟨.butterfly, 71, some 5, .register 69, .register 70, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 29 (.register 71))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 18 (.register 28) (.register 29))⟩,
  ⟨none, .scalar (.integerBinary .bitAnd false .w32 53 (.register 54) (.immediate (.bits 32 31)))⟩,
  ⟨none, .scalar (.compare .ne (.signed .w32) 6 none (.register 53) (.immediate (.bits 32 0)) none)⟩,
  ⟨(some ⟨6, false⟩), .scalar (.branch 45)⟩,
  ⟨none, .scalar (.shift false false .w32 73 (.register 54) (.immediate (.bits 32 3)))⟩,
  ⟨none, .scalar (.integerBinary .bitAnd false .w32 74 (.register 73) (.immediate (.bits 32 536870908)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 75 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 76 (.register 75) (.register 74))⟩,
  ⟨none, .store ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, .register 18, ⟨.register 76, 0⟩⟩⟩,
  ⟨none, .scalar (.compare .eq (.signed .w32) 8 none (.register 53) (.immediate (.bits 32 0)) none)⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 81 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 80 (.immediate (.bits 32 64)))⟩,
  ⟨none, .barrier ⟨.sync, .register 70, some (.register 80), true⟩⟩,
  ⟨none, .load ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, 30, ⟨.immediate (.bits 32 0), 4⟩⟩⟩,
  ⟨none, .load ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, 31, ⟨.immediate (.bits 32 0), 0⟩⟩⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 32 (.register 31) (.register 30))⟩,
  ⟨none, .scalar (.select (.float .f32) 33 (.register 32) (.register 31) ⟨8, false⟩)⟩,
  ⟨none, .scalar (.move (.raw .w32) 83 (.register 33))⟩,
  ⟨none, .shuffle ⟨.index, 86, some 9, .register 83, .register 81, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 34 (.register 86))⟩,
  ⟨none, .barrier ⟨.sync, .register 70, some (.register 80), true⟩⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 35 (.register 34) (.immediate (.real .f32 0)))⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 123, .register 117⟩⟩,
  ⟨none, .scalar (.shift true false .w64 124 (.register 115) (.immediate (.bits 32 2)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 125 (.register 123) (.register 124))⟩,
  ⟨none, .store ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, .register 35, ⟨.register 125, 0⟩⟩⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 126, .register 116⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 127 (.register 126) (.register 124))⟩,
  ⟨none, .load ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, 36, ⟨.register 127, 0⟩⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 87 (.register 36))⟩,
  ⟨none, .shuffle ⟨.butterfly, 89, some 10, .register 87, .register 57, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 37 (.register 89))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 38 (.register 36) (.register 37))⟩,
  ⟨none, .scalar (.move (.raw .w32) 90 (.register 38))⟩,
  ⟨none, .shuffle ⟨.butterfly, 92, some 11, .register 90, .register 61, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 39 (.register 92))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 40 (.register 38) (.register 39))⟩,
  ⟨none, .scalar (.move (.raw .w32) 93 (.register 40))⟩,
  ⟨none, .shuffle ⟨.butterfly, 94, some 12, .register 93, .register 64, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 41 (.register 94))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 42 (.register 40) (.register 41))⟩,
  ⟨none, .scalar (.move (.raw .w32) 95 (.register 42))⟩,
  ⟨none, .shuffle ⟨.butterfly, 97, some 13, .register 95, .register 67, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 43 (.register 97))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 44 (.register 42) (.register 43))⟩,
  ⟨none, .scalar (.move (.raw .w32) 98 (.register 44))⟩,
  ⟨none, .shuffle ⟨.butterfly, 99, some 14, .register 98, .register 70, .register 56, .register 58⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 45 (.register 99))⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 19 (.register 44) (.register 45))⟩,
  ⟨(some ⟨6, false⟩), .scalar (.branch 91)⟩,
  ⟨none, .scalar (.shift false false .w32 101 (.register 54) (.immediate (.bits 32 3)))⟩,
  ⟨none, .scalar (.integerBinary .bitAnd false .w32 102 (.register 101) (.immediate (.bits 32 536870908)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 103 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 104 (.register 103) (.register 102))⟩,
  ⟨none, .store ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, .register 19, ⟨.register 104, 0⟩⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 107 (.immediate (.bits 32 1)))⟩,
  ⟨none, .barrier ⟨.sync, .register 107, some (.register 80), true⟩⟩,
  ⟨none, .load ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, 46, ⟨.immediate (.bits 32 0), 4⟩⟩⟩,
  ⟨none, .load ⟨.float .f32, .sharedCTA, ⟨.weak, none, .generic⟩, 47, ⟨.immediate (.bits 32 0), 0⟩⟩⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 48 (.register 47) (.register 46))⟩,
  ⟨none, .scalar (.select (.float .f32) 49 (.register 48) (.register 47) ⟨8, false⟩)⟩,
  ⟨none, .scalar (.move (.raw .w32) 110 (.register 49))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 111 (.immediate (.bits 32 31)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 112 (.immediate (.bits 32 (BitVec.ofInt 32 (-1)))))⟩,
  ⟨none, .shuffle ⟨.index, 113, some 16, .register 110, .register 81, .register 111, .register 112⟩⟩,
  ⟨none, .scalar (.move (.raw .w32) 50 (.register 113))⟩,
  ⟨none, .barrier ⟨.sync, .register 107, some (.register 80), true⟩⟩,
  ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 51 (.register 50) (.immediate (.real .f32 0)))⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 128, .register 118⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 130 (.register 128) (.register 124))⟩,
  ⟨none, .store ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, .register 51, ⟨.register 130, 0⟩⟩⟩,
  ⟨none, .scalar .exit⟩
]

def parameterPointer (p : Params) (index : Nat) : BitVec 64 :=
  BitVec.ofNat 64
    (if index = 0 then p.in0 else if index = 1 then p.in1 else if index = 2 then p.out0 else p.out1)

def parameterOffset (slot : Fin 4) : BitVec 64 := BitVec.ofNat 64 (8 * slot.val)

theorem parameterOffset_nat (slot : Fin 4) : (parameterOffset slot).toNat = 8 * slot.val := by
  have hs := slot.isLt
  exact Nat.mod_eq_of_lt (by omega)

def parameterByte (p : Params) (i : Fin 32) : SymbolicByte :=
  integerBytes 8 (parameterPointer p (i.val / 8)) ⟨i.val % 8, by omega⟩

def parameterAccess (slot : Fin 4) (value : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0, parameterOffset slot, 8, by decide,
    by rw [parameterOffset_nat]; have hs := slot.isLt; omega⟩, integerBytes 8 value⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64, .b64, .b64, .b32, .b64, .b64⟩, []⟩, fun address =>
    match address.space with
    | .global 0 =>
      if p.in0 ≤ address.offset.toNat ∧ address.offset.toNat < p.in0 + 256 then
        some ⟨0, address.offset.toNat - p.in0⟩
      else if p.in1 ≤ address.offset.toNat ∧ address.offset.toNat < p.in1 + 256 then
        some ⟨1, address.offset.toNat - p.in1⟩
      else if p.out0 ≤ address.offset.toNat ∧ address.offset.toNat < p.out0 + 256 then
        some ⟨2, address.offset.toNat - p.out0⟩
      else if p.out1 ≤ address.offset.toNat ∧ address.offset.toNat < p.out1 + 256 then
        some ⟨3, address.offset.toNat - p.out1⟩
      else none
    | .kernelParam 0 0 =>
      if address.offset.toNat < 32 then some ⟨4, address.offset.toNat⟩ else none
    | .shared cta =>
      if cta = cta0 ∧ address.offset.toNat < 8 then some ⟨5, address.offset.toNat⟩ else none
    | _ => none,
    EntryParameters.imageOfBytes geometry.launch 32 (parameterByte p)⟩

@[simp] theorem memory_windows (p : Params) : (memory p).addressing.windows = [] := rfl

@[simp] theorem truncate64 (value : BitVec 64) : AddressWidth.b64.truncate value = value := by
  simp [AddressWidth.truncate, AddressWidth.bits, Nat.mod_eq_of_lt value.isLt, BitVec.ofNat_toNat]

noncomputable def buggyKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    KernelLaunch :=
  ⟨buggyProgram, geometry, profile, memory p, initial⟩

noncomputable def fixedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    KernelLaunch :=
  ⟨fixedProgram, geometry, profile, memory p, initial⟩

def ctaSum (a : Tid → ℝ) : ℝ := ∑ t : Tid, a t

/-- Arbitrary total initial memory is quantified. Only actual global inputs, ABI
parameter bytes, alignment, non-wrap, and pairwise buffer disjointness are constrained.
Shared scratch and output global buffers start completely arbitrary. -/
structure Pre (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ) : Prop where
  noWrap : ∀ buffer, p.base buffer + 256 ≤ 2^64
  aligned : ∀ buffer, p.base buffer % 4 = 0
  disjoint : ∀ first last, first ≠ last →
    p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first
  parameterBytes : ∀ (slot : Fin 4) (i : Fin 8),
    initial ⟨4, 8 * slot.val + i.val⟩ = integerBytes 8 (parameterPointer p slot.val) i
  input0 : ∀ (t : Tid) (i : Fin 4),
    initial ⟨0, 4 * t.val + i.val⟩ = realBytes .f32 (a0 t) i
  input1 : ∀ (t : Tid) (i : Fin 4),
    initial ⟨1, 4 * t.val + i.val⟩ = realBytes .f32 (a1 t) i

def Post (a0 a1 : Tid → ℝ) (final : InitialMemory) : Prop :=
  (∀ (t : Tid) (i : Fin 4), final ⟨2, 4 * t.val + i.val⟩ = realBytes .f32 (ctaSum a0) i) ∧
  (∀ (t : Tid) (i : Fin 4), final ⟨3, 4 * t.val + i.val⟩ = realBytes .f32 (ctaSum a1) i)

def demoParams : Params := ⟨0x1000, 0x2000, 0x3000, 0x4000⟩

noncomputable def initialFor (p : Params) (a0 a1 : Tid → ℝ) (other : InitialMemory) :
    InitialMemory := fun byte =>
  if h0 : byte.allocation = 0 ∧ byte.offset < 256 then
    realBytes .f32 (a0 ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, Nat.mod_lt _ (by decide)⟩
  else if h1 : byte.allocation = 1 ∧ byte.offset < 256 then
    realBytes .f32 (a1 ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, Nat.mod_lt _ (by decide)⟩
  else if h4 : byte.allocation = 4 ∧ byte.offset < 32 then
    parameterByte p ⟨byte.offset, h4.2⟩
  else other byte

theorem pre_initialFor (p : Params) (a0 a1 : Tid → ℝ) (other : InitialMemory)
    (noWrap : ∀ buffer, p.base buffer + 256 ≤ 2^64)
    (aligned : ∀ buffer, p.base buffer % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first) :
    Pre p (initialFor p a0 a1 other) a0 a1 := by
  refine ⟨noWrap, aligned, disjoint, ?_, ?_, ?_⟩
  · intro slot i
    have hs := slot.isLt
    have hi := i.isLt
    have hb : 8 * slot.val + i.val < 32 := by omega
    have hq : (8 * slot.val + i.val) / 8 = slot.val := by omega
    have hr : (8 * slot.val + i.val) % 8 = i.val := by omega
    dsimp only [initialFor]
    rw [dif_neg (by simp), dif_neg (by simp), dif_pos ⟨rfl, hb⟩]
    simp [parameterByte, hq, hr]
  · intro t i
    have ht := t.isLt
    have hi := i.isLt
    have hb : 4 * t.val + i.val < 256 := by omega
    have hq : (4 * t.val + i.val) / 4 = t.val := by omega
    have hr : (4 * t.val + i.val) % 4 = i.val := by omega
    dsimp only [initialFor]
    rw [dif_pos ⟨rfl, hb⟩]
    congr 1
    · exact congrArg a0 (Fin.ext hq)
    · exact Fin.ext hr
  · intro t i
    have ht := t.isLt
    have hi := i.isLt
    have hb : 4 * t.val + i.val < 256 := by omega
    have hq : (4 * t.val + i.val) / 4 = t.val := by omega
    have hr : (4 * t.val + i.val) % 4 = i.val := by omega
    dsimp only [initialFor]
    rw [dif_neg (by simp), dif_pos ⟨rfl, hb⟩]
    congr 1
    · exact congrArg a1 (Fin.ext hq)
    · exact Fin.ext hr

theorem demo_pre (a0 a1 : Tid → ℝ) (other : InitialMemory) :
    Pre demoParams (initialFor demoParams a0 a1 other) a0 a1 := by
  apply pre_initialFor
  · intro buffer; cases buffer <;> decide
  · intro buffer; cases buffer <;> decide
  · intro first last hne
    cases first <;> cases last <;> simp_all [Params.base, demoParams]

theorem pre_satisfiable (a0 a1 : Tid → ℝ) :
    ∃ p initial, Pre p initial a0 a1 :=
  ⟨demoParams, initialFor demoParams a0 a1 (fun _ => .bits 0), demo_pre a0 a1 _⟩

theorem memory_global_buffer (p : Params)
    (noWrap : ∀ buffer, p.base buffer + 256 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    (b : Buffer) (off : Nat) (hoff : off < 256) :
    (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.base b + off)⟩ = some ⟨b.alloc, off⟩ := by
  have hb := noWrap b
  have hmod : (p.base b + off) % 2^64 = p.base b + off := Nat.mod_eq_of_lt (by omega)
  have haddr : (BitVec.ofNat 64 (p.base b + off)).toNat = p.base b + off := by
    simpa [BitVec.toNat_ofNat] using hmod
  have hdisj := fun (b' : Buffer) (hne : b ≠ b') => disjoint b b' hne
  simp only [memory, Params.base, Buffer.alloc] at haddr ⊢
  rw [haddr]
  cases b
  · simp [hoff]
  · have h0 := hdisj .in0 (by decide)
    simp only [Params.base] at h0
    have hnot0 : ¬(p.in0 ≤ p.in1 + off ∧ p.in1 + off < p.in0 + 256) := by omega
    simp [hoff, hnot0]
  · have h0 := hdisj .in0 (by decide)
    have h1 := hdisj .in1 (by decide)
    simp only [Params.base] at h0 h1
    have hnot0 : ¬(p.in0 ≤ p.out0 + off ∧ p.out0 + off < p.in0 + 256) := by omega
    have hnot1 : ¬(p.in1 ≤ p.out0 + off ∧ p.out0 + off < p.in1 + 256) := by omega
    simp [hoff, hnot0, hnot1]
  · have h0 := hdisj .in0 (by decide)
    have h1 := hdisj .in1 (by decide)
    have h2 := hdisj .out0 (by decide)
    simp only [Params.base] at h0 h1 h2
    have hnot0 : ¬(p.in0 ≤ p.out1 + off ∧ p.out1 + off < p.in0 + 256) := by omega
    have hnot1 : ¬(p.in1 ≤ p.out1 + off ∧ p.out1 + off < p.in1 + 256) := by omega
    have hnot2 : ¬(p.out0 ≤ p.out1 + off ∧ p.out1 + off < p.out0 + 256) := by omega
    simp [hoff, hnot0, hnot1, hnot2]

def observationSites (p : Params) : List GlobalObservationSite :=
  (List.finRange 4).flatMap fun b : Fin 4 =>
    (List.finRange 256).map fun o : Fin 256 =>
      ⟨⟨.global 0, BitVec.ofNat 64 (p.base (Buffer.ofFin b) + o.val)⟩, ⟨b.val, o.val⟩⟩

def observationDomain (p : Params)
    (noWrap : ∀ buffer, p.base buffer + 256 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first) :
    GlobalObservationDomain (memory p).layout where
  sites := observationSites p
  global := by
    intro site hmem
    simp only [observationSites, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmem
    rcases hmem with ⟨b, o, rfl⟩
    exact ⟨0, rfl⟩
  resolved := by
    intro site hmem
    simp only [observationSites, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmem
    rcases hmem with ⟨b, o, rfl⟩
    simpa [Buffer.ofFin_alloc] using memory_global_buffer p noWrap disjoint (Buffer.ofFin b) o.val o.isLt
  unique := by
    have hmap : (observationSites p).map GlobalObservationSite.physical =
        (List.finRange 4).flatMap fun b : Fin 4 =>
          (List.finRange 256).map fun o : Fin 256 => ⟨b.val, o.val⟩ := by
      simp [observationSites, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap]
    let pairs := (List.finRange 4).product (List.finRange 256)
    have hnodup : pairs.Nodup := (List.nodup_finRange 4).product (List.nodup_finRange 256)
    have hinj : Function.Injective (fun x : Fin 4 × Fin 256 => (⟨x.1.val, x.2.val⟩ : PhysicalByte)) := by
      intro x y h
      rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
      simp only [PhysicalByte.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have heq : (List.finRange 4).flatMap (fun b : Fin 4 =>
        (List.finRange 256).map (fun o : Fin 256 => (⟨b.val, o.val⟩ : PhysicalByte))) =
        pairs.map (fun x => ⟨x.1.val, x.2.val⟩) := by
      simp [pairs, List.product, List.map_flatMap, List.map_map, Function.comp_def]
    rw [heq]
    exact hnodup.map hinj
  covers := by
    intro device offset physical hlay
    have hmap : (observationSites p).map GlobalObservationSite.physical =
        (List.finRange 4).flatMap fun b : Fin 4 =>
          (List.finRange 256).map fun o : Fin 256 => ⟨b.val, o.val⟩ := by
      simp [observationSites, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap]
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    cases device with
    | zero =>
      simp only [memory] at hlay
      split_ifs at hlay with h0 h1 h2 h3
      · cases hlay
        exact ⟨⟨0, by decide⟩, ⟨offset.toNat - p.in0, by omega⟩, rfl⟩
      · cases hlay
        exact ⟨⟨1, by decide⟩, ⟨offset.toNat - p.in1, by omega⟩, rfl⟩
      · cases hlay
        exact ⟨⟨2, by decide⟩, ⟨offset.toNat - p.out0, by omega⟩, rfl⟩
      · cases hlay
        exact ⟨⟨3, by decide⟩, ⟨offset.toNat - p.out1, by omega⟩, rfl⟩
    | succ d =>
      simp [memory] at hlay

end Cutlass.Bug0007CtaReduce
