import Common.Proof
import Frontend.Parameters
import cutlass.Bug0018PipelineTail.BuggyPtx
import cutlass.Bug0018PipelineTail.FixedPtx

namespace Cutlass.Bug0018PipelineTail
open PTX.Model

abbrev Tid := Fin 2
abbrev Word32 := BitVec 32
abbrev Word64 := BitVec 64

structure Params where
  aBase : Nat
  outBase : Nat
  kTiles : Nat
  deriving DecidableEq, Repr

def geometry : LaunchGeometry := ⟨⟨0, 0⟩, ⟨1, 1, 1⟩, ⟨2, 1, 1⟩, ⟨1, 1, 1⟩⟩

def coord (t : Tid) : ThreadCoord geometry :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    ⟨t, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

def thread (t : Tid) : ThreadId := geometry.threadId (coord t)

def cta0 : CTAId := ⟨⟨0, 0, 0⟩, 0⟩

theorem thread_cta (t : Tid) : (thread t).cta = cta0 := by
  fin_cases t <;> rfl

theorem thread_device (t : Tid) : (thread t).cta.cluster.device = 0 := by
  fin_cases t <;> rfl

theorem thread_injective {t1 t2 : Tid} (h : thread t1 = thread t2) : t1 = t2 := by
  fin_cases t1 <;> fin_cases t2 <;> first | rfl | cases h

theorem coord_eq (c : ThreadCoord geometry) : c = coord ⟨c.localThread.x.val, c.localThread.x.isLt⟩ := by
  rcases c with ⟨⟨bx, by_, bz⟩, ⟨tx, ty, tz⟩⟩
  have hbx : bx = ⟨0, by decide⟩ := Fin.ext (by have := bx.isLt; simp [geometry] at this; omega)
  have hby : by_ = ⟨0, by decide⟩ := Fin.ext (by have := by_.isLt; simp [geometry] at this; omega)
  have hbz : bz = ⟨0, by decide⟩ := Fin.ext (by have := bz.isLt; simp [geometry] at this; omega)
  have hty : ty = ⟨0, by decide⟩ := Fin.ext (by have := ty.isLt; simp [geometry] at this; omega)
  have htz : tz = ⟨0, by decide⟩ := Fin.ext (by have := tz.isLt; simp [geometry] at this; omega)
  subst hbx hby hbz hty htz; rfl

theorem geometry_threadCoords : geometry.threadCoords = [coord 0, coord 1] := rfl

def addressSymbols : List PTX.Model.Source.AddressSymbol :=
  [ ⟨"bug0018_pipeline_tail_param_0", 64, 0⟩
  , ⟨"bug0018_pipeline_tail_param_1", 64, 8⟩
  , ⟨"bug0018_pipeline_tail_param_2", 64, 16⟩
  , ⟨"_ZZ21bug0018_pipeline_tailE4smem", 32, 0⟩ ]

/-- Exact lowered `buggy.ptx` (50 instructions): omits `if (rem == 1)` before the pipeline tail. -/
def buggyProgram : List Instruction :=
[
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 54, ⟨.immediate (.bits 64 0), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 55, ⟨.immediate (.bits 64 8), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, 21, ⟨.immediate (.bits 64 16), 0⟩⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 32 (.special .tidX))⟩,
  ⟨none, .scalar (.compare .ne (.signed .w32) 1 none (.register 32) (.immediate (.bits 32 0)) none)⟩,
  ⟨some ⟨1, false⟩, .scalar (.branch 24)⟩,
  ⟨none, .scalar (.compare .eq (.signed .w32) 2 none (.register 21) (.immediate (.bits 32 0)) none)⟩,
  ⟨some ⟨2, false⟩, .scalar (.branch 20)⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 52, .register 54⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 46 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 27 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.product .wide false .w32 56 (.register 46) (.immediate (.bits 32 4)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 57 (.register 52) (.register 56))⟩,
  ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 25, ⟨.register 57, 0⟩⟩⟩,
  ⟨none, .scalar (.shift true false .w32 26 (.register 46) (.immediate (.bits 32 2)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 28 (.register 27) (.register 26))⟩,
  ⟨none, .store ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, .register 25, ⟨.register 28, 0⟩⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 46 (.register 46) (.immediate (.bits 32 1)))⟩,
  ⟨none, .scalar (.compare .lt (.unsigned .w32) 3 none (.register 46) (.register 21) none)⟩,
  ⟨some ⟨3, false⟩, .scalar (.branch 11)⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 31 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 29 (.register 31) (.immediate (.bits 32 64)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 30 (.immediate (.bits 32 1)))⟩,
  ⟨none, .store ⟨.unsigned .w32, .sharedCTA, ⟨.release, some .cta, .generic⟩, .register 30, ⟨.register 29, 0⟩⟩⟩,
  ⟨none, .scalar (.compare .eq (.signed .w32) 4 none (.register 32) (.immediate (.bits 32 0)) none)⟩,
  ⟨some ⟨4, false⟩, .scalar (.branch 49)⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 53, .register 55⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 36 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 35 (.register 36) (.immediate (.bits 32 64)))⟩,
  ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.acquire, some .cta, .generic⟩, 34, ⟨.register 35, 0⟩⟩⟩,
  ⟨none, .scalar (.compare .eq (.signed .w32) 5 none (.register 34) (.immediate (.bits 32 0)) none)⟩,
  ⟨some ⟨5, false⟩, .scalar (.branch 29)⟩,
  ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 37, ⟨.immediate (.bits 32 0), 0⟩⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 48 (.register 21) (.immediate (.bits 32 4294967295#32)))⟩,
  ⟨none, .scalar (.compare .lt (.unsigned .w32) 6 none (.register 48) (.immediate (.bits 32 2)) none)⟩,
  ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 38, ⟨.immediate (.bits 32 0), 4⟩⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 50 (.register 38) (.register 37))⟩,
  ⟨some ⟨6, false⟩, .scalar (.branch 48)⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 49 (.immediate (.bits 32 1)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 48 (.register 48) (.immediate (.bits 32 4294967295#32)))⟩,
  ⟨none, .scalar (.compare .gt (.unsigned .w32) 7 none (.register 48) (.immediate (.bits 32 1)) none)⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 18 (.register 49) (.immediate (.bits 32 1)))⟩,
  ⟨none, .scalar (.shift true false .w32 42 (.register 49) (.immediate (.bits 32 2)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 44 (.register 36) (.register 42))⟩,
  ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 45, ⟨.register 44, 4⟩⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 50 (.register 45) (.register 50))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 49 (.register 18))⟩,
  ⟨some ⟨7, false⟩, .scalar (.branch 39)⟩,
  ⟨none, .store ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, .register 50, ⟨.register 53, 0⟩⟩⟩,
  ⟨none, .scalar .exit⟩
]

/-- Exact lowered `fixed.ptx` (54 instructions): guards the pipeline tail with `if (rem == 1)` (CUTLASS PR #2275). -/
def fixedProgram : List Instruction :=
[
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 65, ⟨.immediate (.bits 64 0), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 66, ⟨.immediate (.bits 64 8), 0⟩⟩⟩,
  ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, 26, ⟨.immediate (.bits 64 16), 0⟩⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 37 (.special .tidX))⟩,
  ⟨none, .scalar (.compare .ne (.signed .w32) 1 none (.register 37) (.immediate (.bits 32 0)) none)⟩,
  ⟨some ⟨1, false⟩, .scalar (.branch 24)⟩,
  ⟨none, .scalar (.compare .eq (.signed .w32) 2 none (.register 26) (.immediate (.bits 32 0)) none)⟩,
  ⟨some ⟨2, false⟩, .scalar (.branch 20)⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 63, .register 65⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 54 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 32 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.product .wide false .w32 67 (.register 54) (.immediate (.bits 32 4)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w64 68 (.register 63) (.register 67))⟩,
  ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 30, ⟨.register 68, 0⟩⟩⟩,
  ⟨none, .scalar (.shift true false .w32 31 (.register 54) (.immediate (.bits 32 2)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 33 (.register 32) (.register 31))⟩,
  ⟨none, .store ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, .register 30, ⟨.register 33, 0⟩⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 54 (.register 54) (.immediate (.bits 32 1)))⟩,
  ⟨none, .scalar (.compare .lt (.unsigned .w32) 3 none (.register 54) (.register 26) none)⟩,
  ⟨some ⟨3, false⟩, .scalar (.branch 11)⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 36 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 34 (.register 36) (.immediate (.bits 32 64)))⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 35 (.immediate (.bits 32 1)))⟩,
  ⟨none, .store ⟨.unsigned .w32, .sharedCTA, ⟨.release, some .cta, .generic⟩, .register 35, ⟨.register 34, 0⟩⟩⟩,
  ⟨none, .scalar (.compare .eq (.signed .w32) 4 none (.register 37) (.immediate (.bits 32 0)) none)⟩,
  ⟨some ⟨4, false⟩, .scalar (.branch 53)⟩,
  ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 64, .register 66⟩⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 41 (.immediate (.bits 32 0)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 40 (.register 41) (.immediate (.bits 32 64)))⟩,
  ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.acquire, some .cta, .generic⟩, 39, ⟨.register 40, 0⟩⟩⟩,
  ⟨none, .scalar (.compare .eq (.signed .w32) 5 none (.register 39) (.immediate (.bits 32 0)) none)⟩,
  ⟨some ⟨5, false⟩, .scalar (.branch 29)⟩,
  ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 58, ⟨.immediate (.bits 32 0), 0⟩⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 55 (.register 26) (.immediate (.bits 32 4294967295#32)))⟩,
  ⟨none, .scalar (.compare .lt (.unsigned .w32) 6 none (.register 55) (.immediate (.bits 32 2)) none)⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 59 (.immediate (.bits 32 1)))⟩,
  ⟨some ⟨6, false⟩, .scalar (.branch 46)⟩,
  ⟨none, .scalar (.move (.unsigned .w32) 59 (.immediate (.bits 32 1)))⟩,
  ⟨none, .scalar (.shift true false .w32 46 (.register 59) (.immediate (.bits 32 2)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 48 (.register 41) (.register 46))⟩,
  ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 49, ⟨.register 48, 0⟩⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 58 (.register 49) (.register 58))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 59 (.register 59) (.immediate (.bits 32 1)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 55 (.register 55) (.immediate (.bits 32 4294967295#32)))⟩,
  ⟨none, .scalar (.compare .gt (.unsigned .w32) 7 none (.register 55) (.immediate (.bits 32 1)) none)⟩,
  ⟨some ⟨7, false⟩, .scalar (.branch 38)⟩,
  ⟨none, .scalar (.compare .ne (.signed .w32) 8 none (.register 55) (.immediate (.bits 32 1)) none)⟩,
  ⟨some ⟨8, false⟩, .scalar (.branch 52)⟩,
  ⟨none, .scalar (.shift true false .w32 50 (.register 59) (.immediate (.bits 32 2)))⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 52 (.register 41) (.register 50))⟩,
  ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 53, ⟨.register 52, 0⟩⟩⟩,
  ⟨none, .scalar (.integerBinary .add true .w32 58 (.register 53) (.register 58))⟩,
  ⟨none, .store ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, .register 58, ⟨.register 64, 0⟩⟩⟩,
  ⟨none, .scalar .exit⟩
]

/-! ### Memory Layout, Parameters, and Specification -/

def parameterByte (p : Params) (i : Fin 20) : SymbolicByte :=
  if h0 : i.val < 8 then
    integerBytes 8 (BitVec.ofNat 64 p.aBase) ⟨i.val, h0⟩
  else if h1 : i.val < 16 then
    integerBytes 8 (BitVec.ofNat 64 p.outBase) ⟨i.val - 8, by omega⟩
  else
    integerBytes 4 (BitVec.ofNat 32 p.kTiles) ⟨i.val - 16, by omega⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64, .b64, .b64, .b32, .b64, .b64⟩, []⟩, fun address =>
    match address.space with
    | .kernelParam 0 0 =>
      if address.offset.toNat < 20 then some ⟨0, address.offset.toNat⟩ else none
    | .global 0 =>
      if p.aBase ≤ address.offset.toNat ∧ address.offset.toNat < p.aBase + 64 then
        some ⟨1, address.offset.toNat - p.aBase⟩
      else if p.outBase ≤ address.offset.toNat ∧ address.offset.toNat < p.outBase + 4 then
        some ⟨2, address.offset.toNat - p.outBase⟩
      else none
    | .shared cta =>
      if cta = cta0 ∧ address.offset.toNat < 68 then
        some ⟨3, address.offset.toNat⟩
      else none
    | _ => none,
    EntryParameters.imageOfBytes geometry.launch 20 (parameterByte p)⟩

@[simp] theorem memory_windows (p : Params) : (memory p).addressing.windows = [] := rfl

@[simp] theorem truncate64 (v : Word64) : AddressWidth.b64.truncate v = v := by
  simp [AddressWidth.truncate, AddressWidth.bits, Nat.mod_eq_of_lt v.isLt, BitVec.ofNat_toNat]

@[simp] theorem truncate32_ofNat (n : Nat) (h : n < 2^32) :
    AddressWidth.b32.truncate (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddressWidth.truncate, AddressWidth.bits, BitVec.toNat_ofNat]
  omega

def buggyKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨buggyProgram, geometry, profile, memory p, initial⟩

def fixedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨fixedProgram, geometry, profile, memory p, initial⟩

def expectedSum (A : Fin 16 → Word32) : Nat → Word32
  | 0 => 0#32
  | k + 1 => expectedSum A k + if h : k < 16 then A ⟨k, h⟩ else 0#32

theorem expectedSum_succ {A : Fin 16 → Word32} {k : Nat} (hk : k < 16) :
    expectedSum A (k + 1) = expectedSum A k + A ⟨k, hk⟩ := by
  simp [expectedSum, hk]

theorem expectedSum_one (A : Fin 16 → Word32) :
    expectedSum A 1 = A ⟨0, by decide⟩ := by
  simp [expectedSum]

structure Pre (p : Params) (initial : InitialMemory) (A : Fin 16 → Word32) : Prop where
  kPos : 1 ≤ p.kTiles
  kBound : p.kTiles ≤ 15
  aNoWrap : p.aBase + 64 ≤ 2^64
  outNoWrap : p.outBase + 4 ≤ 2^64
  aAligned : p.aBase % 4 = 0
  outAligned : p.outBase % 4 = 0
  disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase
  parameterBytes : ∀ i : Fin 20, initial ⟨0, i.val⟩ = parameterByte p i
  inputA : ∀ (idx : Fin 16) (b : Fin 4),
    initial ⟨1, 4 * idx.val + b.val⟩ = integerBytes 4 (A idx) b
  flagInit : ∀ b : Fin 4,
    initial ⟨3, 64 + b.val⟩ = integerBytes 4 0#32 b

def Post (p : Params) (A : Fin 16 → Word32) (final : InitialMemory) : Prop :=
  ∀ b : Fin 4, final ⟨2, b.val⟩ = integerBytes 4 (expectedSum A p.kTiles) b

def demoParams : Params := ⟨0x1000, 0x2000, 1⟩

def initialFor (p : Params) (A : Fin 16 → Word32) (other : InitialMemory) : InitialMemory :=
  fun byte =>
    if h0 : byte.allocation = 0 ∧ byte.offset < 20 then
      parameterByte p ⟨byte.offset, h0.2⟩
    else if h1 : byte.allocation = 1 ∧ byte.offset < 64 then
      integerBytes 4 (A ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, Nat.mod_lt _ (by decide)⟩
    else if h3 : byte.allocation = 3 ∧ 64 ≤ byte.offset ∧ byte.offset < 68 then
      integerBytes 4 0#32 ⟨byte.offset - 64, by omega⟩
    else other byte

theorem pre_initialFor (p : Params) (A : Fin 16 → Word32) (other : InitialMemory)
    (kPos : 1 ≤ p.kTiles) (kBound : p.kTiles ≤ 15)
    (aNoWrap : p.aBase + 64 ≤ 2^64) (outNoWrap : p.outBase + 4 ≤ 2^64)
    (aAligned : p.aBase % 4 = 0) (outAligned : p.outBase % 4 = 0)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase) :
    Pre p (initialFor p A other) A := by
  refine ⟨kPos, kBound, aNoWrap, outNoWrap, aAligned, outAligned, disjoint, ?_, ?_, ?_⟩
  · intro i; simp [initialFor, i.isLt]
  · intro idx b
    have hlt : 4 * idx.val + b.val < 64 := by have := idx.isLt; have := b.isLt; omega
    have hq : (4 * idx.val + b.val) / 4 = idx.val := by have := b.isLt; omega
    have hr : (4 * idx.val + b.val) % 4 = b.val := by have := b.isLt; omega
    simp [initialFor, hlt, hq, hr]
  · intro b
    have hge : 64 ≤ 64 + b.val := by omega
    have hlt : 64 + b.val < 68 := by have := b.isLt; omega
    simp [initialFor, hge, hlt]

theorem pre_satisfiable : ∃ p initial A, Pre p initial A := by
  refine ⟨demoParams, initialFor demoParams (fun _ => 0#32) (fun _ => .bits 0), fun _ => 0#32, ?_⟩
  exact pre_initialFor demoParams (fun _ => 0#32) (fun _ => .bits 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Layout & Observation Helpers -/

theorem memory_param (p : Params) (off : Nat) (h : off < 20) :
    (memory p).layout ⟨.kernelParam 0 0, BitVec.ofNat 64 off⟩ = some ⟨0, off⟩ := by
  have hoff : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  simp [memory, hoff, h]

theorem memory_global_a (p : Params) (aNoWrap : p.aBase + 64 ≤ 2^64) (off : Nat) (h : off < 64) :
    (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.aBase + off)⟩ = some ⟨1, off⟩ := by
  have hoff : (BitVec.ofNat 64 (p.aBase + off)).toNat = p.aBase + off := Nat.mod_eq_of_lt (by omega)
  have hge : p.aBase ≤ p.aBase + off := by omega
  have hlt : p.aBase + off < p.aBase + 64 := by omega
  simp [memory, hoff, hge, hlt]

theorem memory_global_out (p : Params) (outNoWrap : p.outBase + 4 ≤ 2^64)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase) (off : Nat) (h : off < 4) :
    (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.outBase + off)⟩ = some ⟨2, off⟩ := by
  have hoff : (BitVec.ofNat 64 (p.outBase + off)).toNat = p.outBase + off := Nat.mod_eq_of_lt (by omega)
  have hnotA : ¬ (p.aBase ≤ p.outBase + off ∧ p.outBase + off < p.aBase + 64) := by omega
  have hge : p.outBase ≤ p.outBase + off := by omega
  have hlt : p.outBase + off < p.outBase + 4 := by omega
  simp [memory, hoff, hnotA, hge, hlt]

theorem memory_shared (p : Params) (off : Nat) (h : off < 68) :
    (memory p).layout ⟨.shared cta0, BitVec.ofNat 64 off⟩ = some ⟨3, off⟩ := by
  have hoff : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  simp [memory, hoff, h]

def aSites (p : Params) : List GlobalObservationSite :=
  (List.finRange 64).map fun i => ⟨⟨.global 0, BitVec.ofNat 64 (p.aBase + i.val)⟩, ⟨1, i.val⟩⟩

def outSites (p : Params) : List GlobalObservationSite :=
  (List.finRange 4).map fun i => ⟨⟨.global 0, BitVec.ofNat 64 (p.outBase + i.val)⟩, ⟨2, i.val⟩⟩

def observationSites (p : Params) : List GlobalObservationSite :=
  aSites p ++ outSites p

private theorem aSites_nodup (p : Params) :
    ((aSites p).map GlobalObservationSite.physical).Nodup := by
  simp only [aSites, List.map_map, Function.comp_def]
  exact (List.nodup_finRange _).map (fun _ _ h => Fin.ext (by injection h))

private theorem outSites_nodup (p : Params) :
    ((outSites p).map GlobalObservationSite.physical).Nodup := by
  simp only [outSites, List.map_map, Function.comp_def]
  exact (List.nodup_finRange _).map (fun _ _ h => Fin.ext (by injection h))

def observationDomain (p : Params) (aNoWrap : p.aBase + 64 ≤ 2^64) (outNoWrap : p.outBase + 4 ≤ 2^64)
    (disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase) :
    GlobalObservationDomain (memory p).layout where
  sites := observationSites p
  global := by
    intro site hs
    simp only [observationSites, aSites, outSites, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨0, rfl⟩
  resolved := by
    intro site hs
    simp only [observationSites, aSites, outSites, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact memory_global_a p aNoWrap i.val i.isLt
    · exact memory_global_out p outNoWrap disjoint i.val i.isLt
  unique := by
    simp only [observationSites, List.map_append]
    rw [List.nodup_append]
    refine ⟨aSites_nodup p, outSites_nodup p, ?_⟩
    intro x hx y hy hxy
    simp only [aSites, outSites, List.mem_map, List.mem_finRange, true_and] at hx hy
    rcases hx with ⟨_, ⟨_, rfl⟩, rfl⟩; rcases hy with ⟨_, ⟨_, rfl⟩, rfl⟩; cases hxy
  covers := by
    intro d offset byte hlay
    cases d with
    | zero =>
      simp only [memory] at hlay
      split_ifs at hlay with h1 h2
      · injection hlay with hb; subst hb
        apply List.mem_map.mpr
        refine ⟨⟨⟨.global 0, BitVec.ofNat 64 (p.aBase + (offset.toNat - p.aBase))⟩,
            ⟨1, offset.toNat - p.aBase⟩⟩, ?_, rfl⟩
        simp only [observationSites, aSites, List.mem_append, List.mem_map]
        left; exact ⟨⟨offset.toNat - p.aBase, by omega⟩, List.mem_finRange _, rfl⟩
      · injection hlay with hb; subst hb
        apply List.mem_map.mpr
        refine ⟨⟨⟨.global 0, BitVec.ofNat 64 (p.outBase + (offset.toNat - p.outBase))⟩,
            ⟨2, offset.toNat - p.outBase⟩⟩, ?_, rfl⟩
        simp only [observationSites, outSites, List.mem_append, List.mem_map]
        right; exact ⟨⟨offset.toNat - p.outBase, by omega⟩, List.mem_finRange _, rfl⟩
    | succ _ => simp [memory] at hlay

end Cutlass.Bug0018PipelineTail
