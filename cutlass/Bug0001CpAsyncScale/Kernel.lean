import Common.Proof
import Frontend.Parameters
import cutlass.Bug0001CpAsyncScale.BuggyPtx
import cutlass.Bug0001CpAsyncScale.FixedPtx

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model

abbrev Tid := Fin 4
abbrev Word32 := BitVec 32

inductive Buffer where
  | stage0 | prevSmem | out
  deriving DecidableEq, Repr

def Buffer.alloc : Buffer → Nat
  | .stage0 => 0
  | .prevSmem => 1
  | .out => 2

structure Params where
  stage0 : Nat
  prevSmem : Nat
  out : Nat
  deriving DecidableEq, Repr

def Params.base (p : Params) : Buffer → Nat
  | .stage0 => p.stage0
  | .prevSmem => p.prevSmem
  | .out => p.out

def geometry : LaunchGeometry := ⟨⟨0, 0⟩, ⟨1, 1, 1⟩, ⟨4, 1, 1⟩, ⟨1, 1, 1⟩⟩

def coord (t : Tid) : ThreadCoord geometry :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    ⟨⟨t.val, t.isLt⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

def thread (t : Tid) : ThreadId := geometry.threadId (coord t)

def cta0 : CTAId := ⟨⟨0, 0, 0⟩, 0⟩

def peerTid (t : Tid) : Tid := ⟨t.val ^^^ 2, by fin_cases t <;> decide⟩

def smemSymbol : String := "_ZZ22bug0001_cp_async_scaleE4smem"

def addressSymbols : List PTX.Model.Source.AddressSymbol :=
  [ ⟨"bug0001_cp_async_scale_param_0", 64, 0⟩
  , ⟨"bug0001_cp_async_scale_param_1", 64, 8⟩
  , ⟨"bug0001_cp_async_scale_param_2", 64, 16⟩
  , ⟨smemSymbol, 32, 0⟩ ]

def buggyProgram : List Instruction :=
  [ ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 11, ⟨.immediate (.bits 64 0), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 12, ⟨.immediate (.bits 64 8), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 13, ⟨.immediate (.bits 64 16), 0⟩⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 14, .register 13⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 15, .register 12⟩⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 2 (.special .tidX))⟩
  , ⟨none, .scalar (.product .wide false .w32 16 (.register 2) (.immediate (.bits 32 4)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 17 (.register 15) (.register 16))⟩
  , ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 3, ⟨.register 17, 0⟩⟩⟩
  , ⟨none, .scalar (.shift true false .w32 4 (.register 2) (.immediate (.bits 32 2)))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 5 (.immediate (.bits 32 0)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 1 (.register 5) (.register 4))⟩
  , ⟨none, .store ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, .register 3, ⟨.register 1, 0⟩⟩⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 10 (.register 11) (.register 16))⟩
  , ⟨none, .cpAsync ⟨.b4, .all, ⟨.register 10, 0⟩, ⟨.register 1, 0⟩, .full⟩⟩
  , ⟨none, .asyncCommit .copy⟩
  , ⟨none, .asyncWait ⟨.copy, 0, .full⟩⟩
  , ⟨none, .barrier ⟨.sync, .immediate (.bits 32 0), none, true⟩⟩
  , ⟨none, .scalar (.integerBinary .bitXor false .w32 6 (.register 4) (.immediate (.bits 32 8)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 7 (.register 5) (.register 6))⟩
  , ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 8, ⟨.register 7, 0⟩⟩⟩
  , ⟨none, .scalar (.integerBinary .bitXor false .w64 18 (.register 16) (.immediate (.bits 64 8)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 19 (.register 14) (.register 18))⟩
  , ⟨none, .store ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, .register 8, ⟨.register 19, 0⟩⟩⟩
  , ⟨none, .scalar .exit⟩ ]

def fixedProgram : List Instruction :=
  [ ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 20, ⟨.immediate (.bits 64 0), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 22, ⟨.immediate (.bits 64 8), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 21, ⟨.immediate (.bits 64 16), 0⟩⟩⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 3 (.special .tidX))⟩
  , ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ 19 (.register 3))⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 23, .register 22⟩⟩
  , ⟨none, .scalar (.product .wide false .w32 24 (.register 3) (.immediate (.bits 32 4)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 25 (.register 23) (.register 24))⟩
  , ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 4, ⟨.register 25, 0⟩⟩⟩
  , ⟨none, .scalar (.shift true false .w32 5 (.register 3) (.immediate (.bits 32 2)))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 6 (.immediate (.bits 32 0)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 7 (.register 6) (.register 5))⟩
  , ⟨none, .store ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, .register 4, ⟨.register 7, 0⟩⟩⟩
  , ⟨none, .scalar (.compare .gt (.unsigned .w32) 1 none (.register 3) (.immediate (.bits 32 1)) none)⟩
  , ⟨some ⟨1, false⟩, .scalar (.branch 23)⟩
  , ⟨none, .scalar (.integerConvert ⟨false, .w64, false, .w32⟩ 9 (.register 19))⟩
  , ⟨none, .scalar (.shift true false .w32 10 (.register 9) (.immediate (.bits 32 2)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 8 (.register 10) (.register 6))⟩
  , ⟨none, .scalar (.shift true false .w64 27 (.register 19) (.immediate (.bits 32 2)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 26 (.register 20) (.register 27))⟩
  , ⟨none, .cpAsync ⟨.b4, .all, ⟨.register 26, 0⟩, ⟨.register 8, 0⟩, .full⟩⟩
  , ⟨none, .asyncCommit .copy⟩
  , ⟨none, .asyncWait ⟨.copy, 0, .full⟩⟩
  , ⟨none, .scalar (.integerConvert ⟨false, .w64, false, .w32⟩ 12 (.register 19))⟩
  , ⟨none, .barrier ⟨.sync, .immediate (.bits 32 0), none, true⟩⟩
  , ⟨none, .scalar (.shift true false .w32 13 (.register 12) (.immediate (.bits 32 2)))⟩
  , ⟨none, .scalar (.integerBinary .bitXor false .w32 14 (.register 13) (.immediate (.bits 32 8)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 16 (.register 6) (.register 14))⟩
  , ⟨none, .load ⟨.unsigned .w32, .sharedCTA, ⟨.weak, none, .generic⟩, 17, ⟨.register 16, 0⟩⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 28, .register 21⟩⟩
  , ⟨none, .scalar (.product .wide false .w32 29 (.register 12) (.immediate (.bits 32 4)))⟩
  , ⟨none, .scalar (.integerBinary .bitXor false .w64 30 (.register 29) (.immediate (.bits 64 8)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 31 (.register 28) (.register 30))⟩
  , ⟨none, .store ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, .register 17, ⟨.register 31, 0⟩⟩⟩
  , ⟨none, .scalar .exit⟩ ]

def parameterByte (p : Params) (i : Fin 24) : SymbolicByte :=
  if h0 : i.val < 8 then
    integerBytes 8 (BitVec.ofNat 64 p.stage0) ⟨i.val, h0⟩
  else if h1 : i.val < 16 then
    integerBytes 8 (BitVec.ofNat 64 p.prevSmem) ⟨i.val - 8, by omega⟩
  else
    integerBytes 8 (BitVec.ofNat 64 p.out) ⟨i.val - 16, by have := i.isLt; omega⟩

def parameterImage (p : Params) : ByteAddress → Option SymbolicByte := fun addr =>
  match addr.space with
  | .kernelParam 0 0 =>
      if h : addr.offset.toNat < 24 then some (parameterByte p ⟨addr.offset.toNat, h⟩) else none
  | _ => none

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64, .b64, .b64, .b32, .b64, .b64⟩, []⟩,
   fun addr =>
     match addr.space with
     | .global 0 =>
         let off := addr.offset.toNat
         if p.stage0 ≤ off ∧ off < p.stage0 + 16 then some ⟨0, off - p.stage0⟩
         else if p.prevSmem ≤ off ∧ off < p.prevSmem + 16 then some ⟨1, off - p.prevSmem⟩
         else if p.out ≤ off ∧ off < p.out + 16 then some ⟨2, off - p.out⟩
         else none
     | .shared owner =>
         if owner = cta0 ∧ addr.offset.toNat < 16 then some ⟨3, addr.offset.toNat⟩ else none
     | .kernelParam 0 0 =>
         if addr.offset.toNat < 24 then some ⟨4, addr.offset.toNat⟩ else none
     | _ => none,
   EntryParameters.imageOfBytes geometry.launch 24 (parameterByte p)⟩

def buggyKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨buggyProgram, geometry, profile, memory p, initial⟩

def fixedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨fixedProgram, geometry, profile, memory p, initial⟩

def expectedOut (s0 prevSmem : Fin 4 → Word32) (t : Tid) : Word32 :=
  if t.val < 2 then s0 t else prevSmem t

/-- Precondition for `BUG-0001`: 3 disjoint 16-byte aligned global buffers (`stage0`, `prevSmem`, `out`),
exact entry parameter bytes, and arbitrary 32-bit scale words. -/
structure Pre (p : Params) (initial : InitialMemory)
    (s0 prevSmem : Fin 4 → Word32) : Prop where
  noWrap : ∀ buf, p.base buf + 16 ≤ 2^64
  aligned : ∀ buf, p.base buf % 4 = 0
  disjoint : ∀ first last, first ≠ last →
    p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first
  parameterBytes : ∀ (i : Fin 24), initial ⟨4, i.val⟩ = parameterByte p i
  stage0Bytes : ∀ (j : Fin 4) (i : Fin 4),
    initial ⟨0, 4 * j.val + i.val⟩ = integerBytes 4 (s0 j) i
  prevSmemBytes : ∀ (j : Fin 4) (i : Fin 4),
    initial ⟨1, 4 * j.val + i.val⟩ = integerBytes 4 (prevSmem j) i

/-- Exact postcondition: `out[0..1]` observe stage 0's `cp.async` scales `s0[0..1]` and
`out[2..3]` preserve stage 1's live scales `prevSmem[2..3]`. -/
def Post (s0 prevSmem : Fin 4 → Word32) (final : InitialMemory) : Prop :=
  ∀ (t : Tid) (i : Fin 4),
    final ⟨2, 4 * t.val + i.val⟩ = integerBytes 4 (expectedOut s0 prevSmem t) i

def demoParams : Params :=
  { stage0 := 0x1000
    prevSmem := 0x2000
    out := 0x3000 }

def initialFor (p : Params) (s0 prevSmem : Fin 4 → Word32)
    (other : InitialMemory) : InitialMemory :=
  fun byte =>
    if h4 : byte.allocation = 4 ∧ byte.offset < 24 then
      parameterByte p ⟨byte.offset, h4.2⟩
    else if h0 : byte.allocation = 0 ∧ byte.offset < 16 then
      integerBytes 4 (s0 ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, by omega⟩
    else if h1 : byte.allocation = 1 ∧ byte.offset < 16 then
      integerBytes 4 (prevSmem ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, by omega⟩
    else other byte

theorem demo_pre (s0 prevSmem : Fin 4 → Word32) (other : InitialMemory) :
    Pre demoParams (initialFor demoParams s0 prevSmem other) s0 prevSmem where
  noWrap := by intro buf; cases buf <;> decide
  aligned := by intro buf; cases buf <;> decide
  disjoint := by intro a b h; cases a <;> cases b <;> first | exact absurd rfl h | decide
  parameterBytes := by intro i; simp [initialFor, i.isLt]
  stage0Bytes := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [initialFor]
  prevSmemBytes := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [initialFor]

theorem pre_satisfiable (s0 prevSmem : Fin 4 → Word32) :
    ∃ p initial, Pre p initial s0 prevSmem :=
  ⟨demoParams, initialFor demoParams s0 prevSmem (fun _ => .bits 0), demo_pre s0 prevSmem _⟩

theorem memory_global_buffer (p : Params)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first)
    (buf : Buffer) (off : Nat) (hoff : off < 16) :
    (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.base buf + off)⟩ = some ⟨buf.alloc, off⟩ := by
  have hb := noWrap buf
  have hmod : (BitVec.ofNat 64 (p.base buf + off)).toNat = p.base buf + off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hdisj : ∀ other : Buffer, other ≠ buf →
      ¬ (p.base other ≤ p.base buf + off ∧ p.base buf + off < p.base other + 16) := by
    intro other hne
    rcases disjoint other buf hne with h | h <;> omega
  cases buf
  · simp only [memory, Params.base, Buffer.alloc] at *
    rw [hmod]; split_ifs <;> first | omega | (congr 1; simp only [PhysicalByte.mk.injEq, true_and]; omega)
  · have h0 := hdisj .stage0 (by decide)
    simp only [memory, Params.base, Buffer.alloc] at *
    rw [hmod]; split_ifs <;> first | omega | (congr 1; simp only [PhysicalByte.mk.injEq, true_and]; omega)
  · have h0 := hdisj .stage0 (by decide)
    have h1 := hdisj .prevSmem (by decide)
    simp only [memory, Params.base, Buffer.alloc] at *
    rw [hmod]; split_ifs <;> first | omega | (congr 1; simp only [PhysicalByte.mk.injEq, true_and]; omega)

theorem memory_shared_byte (p : Params) (off : Nat) (hoff : off < 16) :
    (memory p).layout ⟨.shared cta0, BitVec.ofNat 64 off⟩ = some ⟨3, off⟩ := by
  have hmod : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp [memory, hmod, hoff]

def bufferSites (p : Params) (buf : Buffer) : List GlobalObservationSite :=
  (List.finRange 16).map fun i =>
    ⟨⟨.global 0, BitVec.ofNat 64 (p.base buf + i.val)⟩, ⟨buf.alloc, i.val⟩⟩

def observationSites (p : Params) : List GlobalObservationSite :=
  bufferSites p .stage0 ++ bufferSites p .prevSmem ++ bufferSites p .out

def observationDomain (p : Params)
    (noWrap : ∀ buf, p.base buf + 16 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 16 ≤ p.base last ∨ p.base last + 16 ≤ p.base first) :
    GlobalObservationDomain (memory p).layout where
  sites := observationSites p
  global := by
    intro site hs
    simp only [observationSites, bufferSites, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hs
    rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> exact ⟨0, rfl⟩
  unique := by
    simp only [observationSites, bufferSites, List.map_append, List.map_map, Function.comp_def,
      List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine List.Nodup.map (fun a b h => Fin.ext (by simpa using congrArg PhysicalByte.offset h)) (List.nodup_finRange 16)
    · refine List.Nodup.map (fun a b h => Fin.ext (by simpa using congrArg PhysicalByte.offset h)) (List.nodup_finRange 16)
    · intro x hx y hy hxy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      simp [Buffer.alloc] at hxy
    · refine List.Nodup.map (fun a b h => Fin.ext (by simpa using congrArg PhysicalByte.offset h)) (List.nodup_finRange 16)
    · intro x hx y hy hxy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with hx | hx <;>
        (obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp [Buffer.alloc] at hxy)
  resolved := by
    intro site hs
    simp only [observationSites, bufferSites, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hs
    rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact memory_global_buffer p noWrap disjoint .stage0 i.val i.isLt
    · exact memory_global_buffer p noWrap disjoint .prevSmem i.val i.isLt
    · exact memory_global_buffer p noWrap disjoint .out i.val i.isLt
  covers := by
    intro device offset byte hlay
    have hdev : device = 0 := by
      cases device with
      | zero => rfl
      | succ _ => simp [memory] at hlay
    subst hdev
    simp only [memory] at hlay
    split_ifs at hlay with h0 h1 h2
    · injection hlay with hbyte; subst hbyte
      have hoff : offset = BitVec.ofNat 64 (p.stage0 + (offset.toNat - p.stage0)) := by
        apply BitVec.eq_of_toNat_eq
        have hb := noWrap .stage0; simp only [Params.base] at hb
        simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine List.mem_map.mpr ⟨⟨⟨.global 0, offset⟩, ⟨0, offset.toNat - p.stage0⟩⟩, ?_, rfl⟩
      simp only [observationSites, bufferSites, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inl ⟨⟨offset.toNat - p.stage0, by omega⟩, by simp only [Params.base, Buffer.alloc, ← hoff]⟩)
    · injection hlay with hbyte; subst hbyte
      have hoff : offset = BitVec.ofNat 64 (p.prevSmem + (offset.toNat - p.prevSmem)) := by
        apply BitVec.eq_of_toNat_eq
        have hb := noWrap .prevSmem; simp only [Params.base] at hb
        simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine List.mem_map.mpr ⟨⟨⟨.global 0, offset⟩, ⟨1, offset.toNat - p.prevSmem⟩⟩, ?_, rfl⟩
      simp only [observationSites, bufferSites, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨⟨offset.toNat - p.prevSmem, by omega⟩, by simp only [Params.base, Buffer.alloc, ← hoff]⟩)
    · injection hlay with hbyte; subst hbyte
      have hoff : offset = BitVec.ofNat 64 (p.out + (offset.toNat - p.out)) := by
        apply BitVec.eq_of_toNat_eq
        have hb := noWrap .out; simp only [Params.base] at hb
        simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine List.mem_map.mpr ⟨⟨⟨.global 0, offset⟩, ⟨2, offset.toNat - p.out⟩⟩, ?_, rfl⟩
      simp only [observationSites, bufferSites, List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inr ⟨⟨offset.toNat - p.out, by omega⟩, by simp only [Params.base, Buffer.alloc, ← hoff]⟩

end Cutlass.Bug0001CpAsyncScale
