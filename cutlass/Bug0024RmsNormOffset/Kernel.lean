import Common.Proof
import Frontend.Parameters
import cutlass.Bug0024RmsNormOffset.BuggyPtx
import cutlass.Bug0024RmsNormOffset.FixedPtx

namespace Cutlass.Bug0024RmsNormOffset
open PTX.Model

abbrev Cta := Fin 2
abbrev Lane := Fin 2

inductive Buffer where
  | in0 | in1 | out0 | out1
  deriving DecidableEq, Repr

def Buffer.ofFin : Fin 4 → Buffer
  | ⟨0, _⟩ => .in0
  | ⟨1, _⟩ => .in1
  | ⟨2, _⟩ => .out0
  | ⟨3, _⟩ => .out1

def Buffer.alloc : Buffer → Nat
  | .in0 => 0
  | .in1 => 1
  | .out0 => 2
  | .out1 => 3

@[simp] theorem Buffer.ofFin_alloc (i : Fin 4) : (Buffer.ofFin i).alloc = i.val := by
  fin_cases i <;> rfl

def Buffer.inFor (b : Cta) : Buffer := if b.val = 0 then .in0 else .in1
def Buffer.outFor (b : Cta) : Buffer := if b.val = 0 then .out0 else .out1

@[simp] theorem Buffer.inFor_alloc (b : Cta) : (Buffer.inFor b).alloc = b.val := by
  fin_cases b <;> rfl

@[simp] theorem Buffer.outFor_alloc (b : Cta) : (Buffer.outFor b).alloc = 2 + b.val := by
  fin_cases b <;> rfl

structure Params where
  xPtr : Nat
  outPtr : Nat
  rowsPerBlock : BitVec 32
  N : BitVec 32
  deriving DecidableEq, Repr

def Params.stride (p : Params) : Nat :=
  p.rowsPerBlock.toNat * p.N.toNat

def Params.base (p : Params) : Buffer → Nat
  | .in0 => p.xPtr
  | .in1 => p.xPtr + 4 * p.stride
  | .out0 => p.outPtr
  | .out1 => p.outPtr + 4 * p.stride

def geometry : LaunchGeometry := ⟨⟨0, 0⟩, ⟨2, 1, 1⟩, ⟨2, 1, 1⟩, ⟨1, 1, 1⟩⟩

def coord (b : Cta) (l : Lane) : ThreadCoord geometry :=
  ⟨⟨⟨b.val, b.isLt⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    ⟨⟨l.val, l.isLt⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

def thread (b : Cta) (l : Lane) : ThreadId :=
  geometry.threadId (coord b l)

def addressSymbols : List PTX.Model.Source.AddressSymbol :=
  [ ⟨"rmsnorm_offset_kernel_param_0", 64, 0⟩
  , ⟨"rmsnorm_offset_kernel_param_1", 64, 8⟩
  , ⟨"rmsnorm_offset_kernel_param_2", 64, 16⟩
  , ⟨"rmsnorm_offset_kernel_param_3", 64, 20⟩ ]

noncomputable def buggyProgram : List Instruction :=
  [ ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 23, ⟨.immediate (.bits 64 0), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 24, ⟨.immediate (.bits 64 8), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, 11, ⟨.immediate (.bits 64 16), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, 12, ⟨.immediate (.bits 64 20), 0⟩⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 25, .register 24⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 26, .register 23⟩⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 13 (.special .ctaidX))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 14 (.special .tidX))⟩
  , ⟨none, .scalar (.product .low true .w32 15 (.register 13) (.register 11))⟩
  , ⟨none, .scalar (.product .low true .w32 16 (.register 15) (.register 12))⟩
  , ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ 27 (.register 16))⟩
  , ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ 28 (.register 14))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 29 (.register 27) (.register 28))⟩
  , ⟨none, .scalar (.shift true false .w64 30 (.register 29) (.immediate (.bits 32 2)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 31 (.register 26) (.register 30))⟩
  , ⟨none, .load ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, 3, ⟨.register 31, 0⟩⟩⟩
  , ⟨none, .scalar (.realBinary .mul .f32 ⟨none, .precise, false, false⟩ 4 (.register 3) (.register 3))⟩
  , ⟨none, .scalar (.move (.raw .w32) 17 (.register 4))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 18 (.immediate (.bits 32 31)))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 19 (.immediate (.bits 32 1)))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 20 (.immediate (.bits 32 3)))⟩
  , ⟨none, .shuffle ⟨.butterfly, 21, some 1, .register 17, .register 19, .register 18, .register 20⟩⟩
  , ⟨none, .scalar (.move (.raw .w32) 5 (.register 21))⟩
  , ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 6 (.register 4) (.register 5))⟩
  , ⟨none, .scalar (.realFma .f32 ⟨some .rn, .precise, false, false⟩ 7 (.register 6)
      (.immediate (.real .f32 ((1 / 2 : ℚ) : ℝ))) (.immediate (.real .f32 ((1 : ℚ) : ℝ))))⟩
  , ⟨none, .scalar (.realUnary .reciprocalSqrt .f32 ⟨none, .approx, false, false⟩ 8 (.register 7))⟩
  , ⟨none, .scalar (.realBinary .mul .f32 ⟨none, .precise, false, false⟩ 9 (.register 3) (.register 8))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 32 (.register 25) (.register 30))⟩
  , ⟨none, .store ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, .register 9, ⟨.register 32, 0⟩⟩⟩
  , ⟨none, .scalar .exit⟩ ]

noncomputable def fixedProgram : List Instruction :=
  [ ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 20, ⟨.immediate (.bits 64 0), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 21, ⟨.immediate (.bits 64 8), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, 11, ⟨.immediate (.bits 64 16), 0⟩⟩⟩
  , ⟨none, .registerMemory (.load ⟨⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, 22, ⟨.immediate (.bits 64 20), 0⟩⟩, 64⟩)⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 23, .register 21⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 24, .register 20⟩⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 12 (.special .ctaidX))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 13 (.special .tidX))⟩
  , ⟨none, .scalar (.product .wide false .w32 25 (.register 11) (.register 12))⟩
  , ⟨none, .scalar (.product .low true .w64 26 (.register 25) (.register 22))⟩
  , ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ 27 (.register 13))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 28 (.register 26) (.register 27))⟩
  , ⟨none, .scalar (.shift true false .w64 29 (.register 28) (.immediate (.bits 32 2)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 30 (.register 24) (.register 29))⟩
  , ⟨none, .load ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, 3, ⟨.register 30, 0⟩⟩⟩
  , ⟨none, .scalar (.realBinary .mul .f32 ⟨none, .precise, false, false⟩ 4 (.register 3) (.register 3))⟩
  , ⟨none, .scalar (.move (.raw .w32) 14 (.register 4))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 15 (.immediate (.bits 32 31)))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 16 (.immediate (.bits 32 1)))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 17 (.immediate (.bits 32 3)))⟩
  , ⟨none, .shuffle ⟨.butterfly, 18, some 1, .register 14, .register 16, .register 15, .register 17⟩⟩
  , ⟨none, .scalar (.move (.raw .w32) 5 (.register 18))⟩
  , ⟨none, .scalar (.realBinary .add .f32 ⟨none, .precise, false, false⟩ 6 (.register 4) (.register 5))⟩
  , ⟨none, .scalar (.realFma .f32 ⟨some .rn, .precise, false, false⟩ 7 (.register 6)
      (.immediate (.real .f32 ((1 / 2 : ℚ) : ℝ))) (.immediate (.real .f32 ((1 : ℚ) : ℝ))))⟩
  , ⟨none, .scalar (.realUnary .reciprocalSqrt .f32 ⟨none, .approx, false, false⟩ 8 (.register 7))⟩
  , ⟨none, .scalar (.realBinary .mul .f32 ⟨none, .precise, false, false⟩ 9 (.register 3) (.register 8))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 31 (.register 23) (.register 29))⟩
  , ⟨none, .store ⟨.float .f32, .global, ⟨.weak, none, .generic⟩, .register 9, ⟨.register 31, 0⟩⟩⟩
  , ⟨none, .scalar .exit⟩ ]

def parameterByte (p : Params) (i : Fin 24) : SymbolicByte :=
  if h0 : i.val < 8 then
    integerBytes 8 (BitVec.ofNat 64 p.xPtr) ⟨i.val, h0⟩
  else if h1 : i.val < 16 then
    integerBytes 8 (BitVec.ofNat 64 p.outPtr) ⟨i.val - 8, by omega⟩
  else if h2 : i.val < 20 then
    integerBytes 4 p.rowsPerBlock ⟨i.val - 16, by omega⟩
  else
    integerBytes 4 p.N ⟨i.val - 20, by omega⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64, .b64, .b64, .b64, .b64, .b64⟩, []⟩, fun address =>
    match address.space with
    | .global 0 =>
      if p.base .in0 ≤ address.offset.toNat ∧ address.offset.toNat < p.base .in0 + 8 then
        some ⟨0, address.offset.toNat - p.base .in0⟩
      else if p.base .in1 ≤ address.offset.toNat ∧ address.offset.toNat < p.base .in1 + 8 then
        some ⟨1, address.offset.toNat - p.base .in1⟩
      else if p.base .out0 ≤ address.offset.toNat ∧ address.offset.toNat < p.base .out0 + 8 then
        some ⟨2, address.offset.toNat - p.base .out0⟩
      else if p.base .out1 ≤ address.offset.toNat ∧ address.offset.toNat < p.base .out1 + 8 then
        some ⟨3, address.offset.toNat - p.base .out1⟩
      else none
    | .kernelParam 0 0 =>
      if address.offset.toNat < 24 then some ⟨4, address.offset.toNat⟩ else none
    | _ => none,
    EntryParameters.imageOfBytes geometry.launch 24 (parameterByte p)⟩

noncomputable def buggyKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨buggyProgram, geometry, profile, memory p, initial⟩

noncomputable def fixedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨fixedProgram, geometry, profile, memory p, initial⟩

noncomputable def rmsNormVal (x0 x1 xi : ℝ) : ℝ :=
  xi * (Real.sqrt ((x0 * x0 + x1 * x1) * (1 / 2 : ℝ) + 1))⁻¹

/-- Precondition quantifying over arbitrary 64-bit base pointers, arbitrary 32-bit
`rowsPerBlock` and `N` (including the 32-bit overflow regime `rowsPerBlock * N ≥ 2^32`),
arbitrary total initial memory, and arbitrary real inputs `x : Cta → Lane → ℝ`. -/
structure Pre (p : Params) (initial : InitialMemory) (x : Cta → Lane → ℝ) : Prop where
  strideMin : 2 ≤ p.stride
  noWrap : ∀ buf, p.base buf + 8 ≤ 2^64
  strideNoWrap : 4 * (p.stride + 2) ≤ 2^64
  aligned : ∀ buf, p.base buf % 4 = 0
  disjoint : ∀ first last, first ≠ last →
    p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first
  parameterBytes : ∀ (i : Fin 24), initial ⟨4, i.val⟩ = parameterByte p i
  inputBytes : ∀ (b : Cta) (l : Lane) (i : Fin 4),
    initial ⟨b.val, 4 * l.val + i.val⟩ = realBytes .f32 (x b l) i

/-- Exact per-CTA RMSNorm postcondition on final observed global memory. -/
def Post (x : Cta → Lane → ℝ) (final : InitialMemory) : Prop :=
  ∀ (b : Cta) (l : Lane) (i : Fin 4),
    final ⟨2 + b.val, 4 * l.val + i.val⟩ =
      realBytes .f32 (rmsNormVal (x b ⟨0, by decide⟩) (x b ⟨1, by decide⟩) (x b l)) i

/-- Concrete 32-bit overflow parameters: `rowsPerBlock = 2`, `N = 2^31`, so
`rowsPerBlock * N = 2^32` (wraps to `0` in 32-bit arithmetic, while 64-bit
byte stride is `16 GiB = 0x400000000`). -/
def overflowParams : Params :=
  ⟨0x1000, 0x1000000000, BitVec.ofNat 32 2, BitVec.ofNat 32 0x80000000⟩

noncomputable def initialFor (p : Params) (x : Cta → Lane → ℝ) (other : InitialMemory) : InitialMemory :=
  fun byte =>
    if h4 : byte.allocation = 4 ∧ byte.offset < 24 then
      parameterByte p ⟨byte.offset, h4.2⟩
    else if h0 : byte.allocation = 0 ∧ byte.offset < 8 then
      realBytes .f32 (x ⟨0, by decide⟩ ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, by show byte.offset % 4 < 4; omega⟩
    else if h1 : byte.allocation = 1 ∧ byte.offset < 8 then
      realBytes .f32 (x ⟨1, by decide⟩ ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, by show byte.offset % 4 < 4; omega⟩
    else other byte

theorem overflow_pre (x : Cta → Lane → ℝ) (other : InitialMemory) :
    Pre overflowParams (initialFor overflowParams x other) x := by
  refine ⟨by decide, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · intro buf; cases buf <;> decide
  · intro buf; cases buf <;> decide
  · intro first last hne
    cases first <;> cases last <;> simp_all [Params.base, Params.stride, overflowParams]
  · intro i
    simp [initialFor, i.isLt]
  · intro b l i
    fin_cases b <;> fin_cases l <;> fin_cases i <;> (simp [initialFor]; rfl)

theorem pre_satisfiable (x : Cta → Lane → ℝ) :
    ∃ p initial, Pre p initial x :=
  ⟨overflowParams, initialFor overflowParams x (fun _ => .bits 0), overflow_pre x _⟩

theorem memory_global_buffer (p : Params)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (buf : Buffer) (off : Nat) (hoff : off < 8) :
    (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.base buf + off)⟩ = some ⟨buf.alloc, off⟩ := by
  have hb := noWrap buf
  have hmod : (p.base buf + off) % 2^64 = p.base buf + off := Nat.mod_eq_of_lt (by omega)
  have haddr : (BitVec.ofNat 64 (p.base buf + off)).toNat = p.base buf + off := by
    simpa [BitVec.toNat_ofNat] using hmod
  have hdisj := fun (b' : Buffer) (hne : buf ≠ b') => disjoint buf b' hne
  simp only [memory, Buffer.alloc] at haddr ⊢
  rw [haddr]
  cases buf
  · simp [hoff]
  · have h0 := hdisj .in0 (by decide)
    have hn0 : ¬(p.base .in0 ≤ p.base .in1 + off ∧ p.base .in1 + off < p.base .in0 + 8) := by omega
    simp [hn0, hoff]
  · have h0 := hdisj .in0 (by decide)
    have h1 := hdisj .in1 (by decide)
    have hn0 : ¬(p.base .in0 ≤ p.base .out0 + off ∧ p.base .out0 + off < p.base .in0 + 8) := by omega
    have hn1 : ¬(p.base .in1 ≤ p.base .out0 + off ∧ p.base .out0 + off < p.base .in1 + 8) := by omega
    simp [hn0, hn1, hoff]
  · have h0 := hdisj .in0 (by decide)
    have h1 := hdisj .in1 (by decide)
    have h2 := hdisj .out0 (by decide)
    have hn0 : ¬(p.base .in0 ≤ p.base .out1 + off ∧ p.base .out1 + off < p.base .in0 + 8) := by omega
    have hn1 : ¬(p.base .in1 ≤ p.base .out1 + off ∧ p.base .out1 + off < p.base .in1 + 8) := by omega
    have hn2 : ¬(p.base .out0 ≤ p.base .out1 + off ∧ p.base .out1 + off < p.base .out0 + 8) := by omega
    simp [hn0, hn1, hn2, hoff]

def observationSites (p : Params) : List GlobalObservationSite :=
  (List.finRange 4).flatMap fun b : Fin 4 =>
    (List.finRange 8).map fun o : Fin 8 =>
      ⟨⟨.global 0, BitVec.ofNat 64 (p.base (Buffer.ofFin b) + o.val)⟩, ⟨b.val, o.val⟩⟩

def observationDomain (p : Params)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first) :
    GlobalObservationDomain (memory p).layout where
  sites := observationSites p
  global := by
    intro site hs
    simp only [observationSites, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hs
    rcases hs with ⟨_, _, rfl⟩
    exact ⟨0, rfl⟩
  resolved := by
    intro site hs
    simp only [observationSites, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hs
    rcases hs with ⟨b, o, rfl⟩
    simpa [Buffer.ofFin_alloc] using memory_global_buffer p noWrap disjoint (Buffer.ofFin b) o.val o.isLt
  unique := by
    have hmap : (observationSites p).map GlobalObservationSite.physical =
        (List.finRange 4).flatMap fun b : Fin 4 =>
          (List.finRange 8).map fun o : Fin 8 => ⟨b.val, o.val⟩ := by
      simp [observationSites, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap]
    decide
  covers := by
    intro device offset byte hlay
    simp only [observationSites, List.mem_map]
    refine ⟨⟨⟨.global device, offset⟩, byte⟩, ?_, rfl⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    cases device with
    | zero =>
      simp only [memory] at hlay
      split_ifs at hlay with h0 h1 h2 h3
      · cases hlay
        exact ⟨⟨0, by decide⟩, ⟨offset.toNat - p.base .in0, by omega⟩, by
          simp [Buffer.ofFin]
          apply BitVec.eq_of_toNat_eq; have := offset.isLt; simp only [BitVec.toNat_ofNat]; omega⟩
      · cases hlay
        exact ⟨⟨1, by decide⟩, ⟨offset.toNat - p.base .in1, by omega⟩, by
          simp [Buffer.ofFin]
          apply BitVec.eq_of_toNat_eq; have := offset.isLt; simp only [BitVec.toNat_ofNat]; omega⟩
      · cases hlay
        exact ⟨⟨2, by decide⟩, ⟨offset.toNat - p.base .out0, by omega⟩, by
          simp [Buffer.ofFin]
          apply BitVec.eq_of_toNat_eq; have := offset.isLt; simp only [BitVec.toNat_ofNat]; omega⟩
      · cases hlay
        exact ⟨⟨3, by decide⟩, ⟨offset.toNat - p.base .out1, by omega⟩, by
          simp [Buffer.ofFin]
          apply BitVec.eq_of_toNat_eq; have := offset.isLt; simp only [BitVec.toNat_ofNat]; omega⟩
    | succ _ =>
      simp [memory] at hlay

end Cutlass.Bug0024RmsNormOffset
