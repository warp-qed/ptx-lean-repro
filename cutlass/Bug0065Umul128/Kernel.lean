import Common.Proof
import Frontend.Parameters
import cutlass.Bug0065Umul128.BuggyPtx
import cutlass.Bug0065Umul128.FixedPtx

namespace Cutlass.Bug0065Umul128
open PTX.Model

abbrev Tid := Fin 1
abbrev Word64 := BitVec 64

inductive Buffer where
  | inA | inB | outLo | outHi
  deriving DecidableEq, Repr

def Buffer.ofFin : Fin 4 → Buffer
  | ⟨0, _⟩ => .inA
  | ⟨1, _⟩ => .inB
  | ⟨2, _⟩ => .outLo
  | ⟨3, _⟩ => .outHi

def Buffer.alloc : Buffer → Nat
  | .inA => 0
  | .inB => 1
  | .outLo => 2
  | .outHi => 3

@[simp] theorem Buffer.ofFin_alloc (i : Fin 4) : (Buffer.ofFin i).alloc = i.val := by
  fin_cases i <;> rfl

structure Params where
  aPtr : Nat
  bPtr : Nat
  loPtr : Nat
  hiPtr : Nat
  deriving DecidableEq, Repr

def Params.base (p : Params) : Buffer → Nat
  | .inA => p.aPtr
  | .inB => p.bPtr
  | .outLo => p.loPtr
  | .outHi => p.hiPtr

def geometry : LaunchGeometry := ⟨⟨0, 0⟩, ⟨1, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 1, 1⟩⟩

def coord0 : ThreadCoord geometry :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

def thread0 : ThreadId := geometry.threadId coord0

def cta0 : CTAId := ⟨⟨0, 0, 0⟩, 0⟩

def addressSymbols : List PTX.Model.Source.AddressSymbol :=
  [ ⟨"umul128_kernel_param_0", 64, 0⟩
  , ⟨"umul128_kernel_param_1", 64, 8⟩
  , ⟨"umul128_kernel_param_2", 64, 16⟩
  , ⟨"umul128_kernel_param_3", 64, 24⟩ ]

def mask32 : Word64 := BitVec.ofNat 64 4294967295
def hiMask32 : Word64 := BitVec.ofInt 64 (-4294967296)

def buggyProgram : List Instruction :=
  [ ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 1, ⟨.immediate (.bits 64 0), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 2, ⟨.immediate (.bits 64 8), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 3, ⟨.immediate (.bits 64 16), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 4, ⟨.immediate (.bits 64 24), 0⟩⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 5, .register 4⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 6, .register 3⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 7, .register 2⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 8, .register 1⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, 9, ⟨.register 8, 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, 10, ⟨.register 7, 0⟩⟩⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 11 (.register 9) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.shift false false .w64 12 (.register 9) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 13 (.register 10) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.shift false false .w64 14 (.register 10) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.product .low true .w64 15 (.register 13) (.register 11))⟩
  , ⟨none, .scalar (.product .low true .w64 16 (.register 14) (.register 11))⟩
  , ⟨none, .scalar (.product .low true .w64 17 (.register 13) (.register 12))⟩
  , ⟨none, .scalar (.product .low true .w64 18 (.register 14) (.register 12))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 19 (.register 17) (.register 16))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 20 (.register 15) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.shift true false .w64 21 (.register 19) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 22 (.register 21) (.register 15))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 23 (.register 22) (.immediate (.bits 64 hiMask32)))⟩
  , ⟨none, .scalar (.integerBinary .bitOr false .w64 24 (.register 23) (.register 20))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 25 (.register 16) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 26 (.register 17) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 27 (.register 26) (.register 18))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 28 (.register 27) (.register 25))⟩
  , ⟨none, .store ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, .register 24, ⟨.register 6, 0⟩⟩⟩
  , ⟨none, .store ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, .register 28, ⟨.register 5, 0⟩⟩⟩
  , ⟨none, .scalar .exit⟩ ]

def fixedProgram : List Instruction :=
  [ ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 3, ⟨.immediate (.bits 64 0), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 4, ⟨.immediate (.bits 64 8), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 5, ⟨.immediate (.bits 64 16), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 6, ⟨.immediate (.bits 64 24), 0⟩⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 7, .register 6⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 8, .register 5⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 9, .register 4⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 10, .register 3⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, 11, ⟨.register 10, 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, 12, ⟨.register 9, 0⟩⟩⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 13 (.register 11) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.shift false false .w64 14 (.register 11) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 15 (.register 12) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.shift false false .w64 16 (.register 12) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.product .low true .w64 17 (.register 15) (.register 13))⟩
  , ⟨none, .scalar (.product .low true .w64 18 (.register 16) (.register 13))⟩
  , ⟨none, .scalar (.product .low true .w64 19 (.register 15) (.register 14))⟩
  , ⟨none, .scalar (.product .low true .w64 20 (.register 16) (.register 14))⟩
  , ⟨none, .scalar (.shift false false .w64 21 (.register 17) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 22 (.register 18) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 23 (.register 21) (.register 22))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 24 (.register 19) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 25 (.register 23) (.register 24))⟩
  , ⟨none, .scalar (.shift true false .w64 1 (.register 25) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w64 26 (.register 17) (.immediate (.bits 64 mask32)))⟩
  , ⟨none, .scalar (.integerBinary .bitOr false .w64 27 (.register 26) (.register 1))⟩
  , ⟨none, .scalar (.shift false false .w64 28 (.register 18) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 29 (.register 28) (.register 20))⟩
  , ⟨none, .scalar (.shift false false .w64 30 (.register 19) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 31 (.register 29) (.register 30))⟩
  , ⟨none, .scalar (.shift false false .w64 32 (.register 25) (.immediate (.bits 32 32)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 33 (.register 31) (.register 32))⟩
  , ⟨none, .store ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, .register 27, ⟨.register 8, 0⟩⟩⟩
  , ⟨none, .store ⟨.unsigned .w64, .global, ⟨.weak, none, .generic⟩, .register 33, ⟨.register 7, 0⟩⟩⟩
  , ⟨none, .scalar .exit⟩ ]

def parameterPointer (p : Params) (index : Nat) : Word64 :=
  BitVec.ofNat 64
    (if index = 0 then p.aPtr
     else if index = 1 then p.bPtr
     else if index = 2 then p.loPtr
     else p.hiPtr)

def parameterOffset (slot : Fin 4) : Word64 :=
  BitVec.ofNat 64 (8 * slot.val)

def parameterByte (p : Params) (i : Fin 32) : SymbolicByte :=
  integerBytes 8 (parameterPointer p (i.val / 8)) ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64, .b64, .b64, .b64, .b64, .b64⟩, []⟩, fun address =>
    match address.space with
    | .global 0 =>
      if p.aPtr ≤ address.offset.toNat ∧ address.offset.toNat < p.aPtr + 8 then
        some ⟨0, address.offset.toNat - p.aPtr⟩
      else if p.bPtr ≤ address.offset.toNat ∧ address.offset.toNat < p.bPtr + 8 then
        some ⟨1, address.offset.toNat - p.bPtr⟩
      else if p.loPtr ≤ address.offset.toNat ∧ address.offset.toNat < p.loPtr + 8 then
        some ⟨2, address.offset.toNat - p.loPtr⟩
      else if p.hiPtr ≤ address.offset.toNat ∧ address.offset.toNat < p.hiPtr + 8 then
        some ⟨3, address.offset.toNat - p.hiPtr⟩
      else none
    | .kernelParam 0 0 =>
      if address.offset.toNat < 32 then some ⟨4, address.offset.toNat⟩ else none
    | _ => none,
    EntryParameters.imageOfBytes geometry.launch 32 (parameterByte p)⟩

@[simp] theorem memory_windows (p : Params) : (memory p).addressing.windows = [] := rfl

def buggyKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨buggyProgram, geometry, profile, memory p, initial⟩

def fixedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨fixedProgram, geometry, profile, memory p, initial⟩

/-- Arbitrary total initial memory is quantified; only global inputs `a`, `b`,
entry parameter bytes, alignment, non-wrap, and pairwise disjointness are constrained. -/
structure Pre (p : Params) (initial : InitialMemory) (a b : Word64) : Prop where
  noWrap : ∀ buf, p.base buf + 8 ≤ 2^64
  aligned : ∀ buf, p.base buf % 8 = 0
  disjoint : ∀ first last, first ≠ last →
    p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first
  parameterBytes : ∀ (slot : Fin 4) (i : Fin 8),
    initial ⟨4, 8 * slot.val + i.val⟩ = integerBytes 8 (parameterPointer p slot.val) i
  inputA : ∀ (i : Fin 8), initial ⟨0, i.val⟩ = integerBytes 8 a i
  inputB : ∀ (i : Fin 8), initial ⟨1, i.val⟩ = integerBytes 8 b i

/-- Exact 128-bit unsigned multiplication postcondition on final observed memory:
`outHi * 2^64 + outLo = a * b`. -/
def Post (a b : Word64) (final : InitialMemory) : Prop :=
  ∃ lo hi : Word64,
    hi.toNat * 2^64 + lo.toNat = a.toNat * b.toNat ∧
    (∀ i : Fin 8, final ⟨2, i.val⟩ = integerBytes 8 lo i) ∧
    (∀ i : Fin 8, final ⟨3, i.val⟩ = integerBytes 8 hi i)

def demoParams : Params := ⟨0x1000, 0x2000, 0x3000, 0x4000⟩

def initialFor (p : Params) (a b : Word64) (other : InitialMemory) : InitialMemory :=
  fun byte =>
    if h4 : byte.allocation = 4 ∧ byte.offset < 32 then
      parameterByte p ⟨byte.offset, h4.2⟩
    else if h0 : byte.allocation = 0 ∧ byte.offset < 8 then
      integerBytes 8 a ⟨byte.offset, h0.2⟩
    else if h1 : byte.allocation = 1 ∧ byte.offset < 8 then
      integerBytes 8 b ⟨byte.offset, h1.2⟩
    else other byte

theorem pre_initialFor (p : Params) (a b : Word64) (other : InitialMemory)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (aligned : ∀ buf, p.base buf % 8 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first) :
    Pre p (initialFor p a b other) a b := by
  refine ⟨noWrap, aligned, disjoint, ?_, ?_, ?_⟩
  · intro slot i
    have hb : 8 * slot.val + i.val < 32 := by have := slot.isLt; have := i.isLt; omega
    have hq : (8 * slot.val + i.val) / 8 = slot.val := by have := i.isLt; omega
    have hr : (8 * slot.val + i.val) % 8 = i.val := by have := i.isLt; omega
    dsimp only [initialFor]
    rw [dif_pos ⟨rfl, hb⟩]
    simp only [parameterByte, hq]
    congr 1; exact Fin.ext hr
  · intro i
    have hi := i.isLt
    dsimp only [initialFor]
    rw [dif_neg (by simp), dif_pos ⟨rfl, hi⟩]
  · intro i
    have hi := i.isLt
    dsimp only [initialFor]
    rw [dif_neg (by simp), dif_neg (by simp), dif_pos ⟨rfl, hi⟩]

theorem demo_pre (a b : Word64) (other : InitialMemory) :
    Pre demoParams (initialFor demoParams a b other) a b := by
  apply pre_initialFor
  · intro buf; cases buf <;> decide
  · intro buf; cases buf <;> decide
  · intro first last hne
    cases first <;> cases last <;> simp_all [Params.base, demoParams]

theorem pre_satisfiable (a b : Word64) :
    ∃ p initial, Pre p initial a b :=
  ⟨demoParams, initialFor demoParams a b (fun _ => .bits 0), demo_pre a b _⟩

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
  simp only [memory, Params.base, Buffer.alloc] at haddr ⊢
  rw [haddr]
  cases buf
  · simp [hoff]
  · have h0 := hdisj .inA (by decide)
    simp only [Params.base] at h0
    have hn0 : ¬(p.aPtr ≤ p.bPtr + off ∧ p.bPtr + off < p.aPtr + 8) := by omega
    simp [hn0, hoff]
  · have h0 := hdisj .inA (by decide)
    have h1 := hdisj .inB (by decide)
    simp only [Params.base] at h0 h1
    have hn0 : ¬(p.aPtr ≤ p.loPtr + off ∧ p.loPtr + off < p.aPtr + 8) := by omega
    have hn1 : ¬(p.bPtr ≤ p.loPtr + off ∧ p.loPtr + off < p.bPtr + 8) := by omega
    simp [hn0, hn1, hoff]
  · have h0 := hdisj .inA (by decide)
    have h1 := hdisj .inB (by decide)
    have h2 := hdisj .outLo (by decide)
    simp only [Params.base] at h0 h1 h2
    have hn0 : ¬(p.aPtr ≤ p.hiPtr + off ∧ p.hiPtr + off < p.aPtr + 8) := by omega
    have hn1 : ¬(p.bPtr ≤ p.hiPtr + off ∧ p.hiPtr + off < p.bPtr + 8) := by omega
    have hn2 : ¬(p.loPtr ≤ p.hiPtr + off ∧ p.hiPtr + off < p.loPtr + 8) := by omega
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
        exact ⟨⟨0, by decide⟩, ⟨offset.toNat - p.aPtr, by omega⟩, by
          simp [Buffer.ofFin, Params.base]
          apply BitVec.eq_of_toNat_eq
          have := offset.isLt
          simp only [BitVec.toNat_ofNat]; omega⟩
      · cases hlay
        exact ⟨⟨1, by decide⟩, ⟨offset.toNat - p.bPtr, by omega⟩, by
          simp [Buffer.ofFin, Params.base]
          apply BitVec.eq_of_toNat_eq
          have := offset.isLt
          simp only [BitVec.toNat_ofNat]; omega⟩
      · cases hlay
        exact ⟨⟨2, by decide⟩, ⟨offset.toNat - p.loPtr, by omega⟩, by
          simp [Buffer.ofFin, Params.base]
          apply BitVec.eq_of_toNat_eq
          have := offset.isLt
          simp only [BitVec.toNat_ofNat]; omega⟩
      · cases hlay
        exact ⟨⟨3, by decide⟩, ⟨offset.toNat - p.hiPtr, by omega⟩, by
          simp [Buffer.ofFin, Params.base]
          apply BitVec.eq_of_toNat_eq
          have := offset.isLt
          simp only [BitVec.toNat_ofNat]; omega⟩
    | succ _ =>
      simp [memory] at hlay

end Cutlass.Bug0065Umul128
