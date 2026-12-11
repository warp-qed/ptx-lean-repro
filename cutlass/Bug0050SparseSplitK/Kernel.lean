import Common.Proof
import Frontend.Parameters
import cutlass.Bug0050SparseSplitK.BuggyPtx
import cutlass.Bug0050SparseSplitK.FixedPtx

namespace Cutlass.Bug0050SparseSplitK
open PTX.Model

abbrev Word32 := BitVec 32
abbrev Word64 := BitVec 64
abbrev Tid := Fin 2

inductive Buffer where
  | inA
  | inB
  | inE
  | outC
  deriving DecidableEq, Repr

def Buffer.alloc : Buffer → Nat
  | .inA  => 0
  | .inB  => 1
  | .inE  => 2
  | .outC => 3

def Buffer.bytes : Buffer → Nat
  | .inA  => 16   -- 4 * u32
  | .inB  => 32   -- 8 * u32
  | .inE  => 64   -- 16 * u32 (covers both fixed E[1] and buggy E[8])
  | .outC => 4    -- 1 * u32 atomic accumulator

theorem Buffer.alloc_injective : Function.Injective Buffer.alloc := by
  intro a b h
  cases a <;> cases b <;> simp [Buffer.alloc] at h <;> rfl

structure Params where
  base : Buffer → Nat
  gemmKSize : Nat

/-- Two Split-K CTAs (`gridDim = (1, 1, 2)`), one thread per CTA (`blockDim = (1, 1, 1)`). -/
def geometry : LaunchGeometry :=
  ⟨⟨0, 0⟩, ⟨1, 1, 2⟩, ⟨1, 1, 1⟩, ⟨1, 1, 1⟩⟩

def coord (k : Tid) : ThreadCoord geometry :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨k.val, k.isLt⟩⟩,
   ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

def thread (k : Tid) : ThreadId := geometry.threadId (coord k)

theorem coord_injective : Function.Injective coord := by
  intro a b h
  have hz : a.val = b.val := by
    have := congrArg (fun c => c.block.z.val) h
    simpa [coord] using this
  exact Fin.ext hz

theorem thread_injective : Function.Injective thread := by
  intro a b h
  have := LaunchGeometry.threadId_injective geometry h
  exact coord_injective this

theorem threadCoord_eq (c : ThreadCoord geometry) : c = coord ⟨c.block.z.val, c.block.z.isLt⟩ := by
  rcases c with ⟨⟨⟨bx, hbx⟩, ⟨by_, hby⟩, ⟨bz, hbz⟩⟩, ⟨⟨tx, htx⟩, ⟨ty, hty⟩, ⟨tz, htz⟩⟩⟩
  simp only [geometry] at hbx hby hbz htx hty htz
  have : bx = 0 := by omega
  have : by_ = 0 := by omega
  have : tx = 0 := by omega
  have : ty = 0 := by omega
  have : tz = 0 := by omega
  subst_vars; rfl

theorem geometry_threadCoords : geometry.threadCoords = [coord 0, coord 1] := by decide

def buggyAddressSymbols : List PTX.Model.Source.AddressSymbol :=
  [ ⟨"bug0050_sparse_splitk_buggy_param_0", 64, 0⟩
  , ⟨"bug0050_sparse_splitk_buggy_param_1", 64, 8⟩
  , ⟨"bug0050_sparse_splitk_buggy_param_2", 64, 16⟩
  , ⟨"bug0050_sparse_splitk_buggy_param_3", 64, 24⟩
  , ⟨"bug0050_sparse_splitk_buggy_param_4", 64, 32⟩ ]

def fixedAddressSymbols : List PTX.Model.Source.AddressSymbol :=
  [ ⟨"bug0050_sparse_splitk_fixed_param_0", 64, 0⟩
  , ⟨"bug0050_sparse_splitk_fixed_param_1", 64, 8⟩
  , ⟨"bug0050_sparse_splitk_fixed_param_2", 64, 16⟩
  , ⟨"bug0050_sparse_splitk_fixed_param_3", 64, 24⟩
  , ⟨"bug0050_sparse_splitk_fixed_param_4", 64, 32⟩ ]

def sparseProgram (eShift : BitVec 32) : List Instruction :=
  [ ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 24, ⟨.immediate (.bits 64 0), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 25, ⟨.immediate (.bits 64 8), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 26, ⟨.immediate (.bits 64 16), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 23, ⟨.immediate (.bits 64 24), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, 5, ⟨.immediate (.bits 64 32), 0⟩⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 27, .register 25⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 28, .register 24⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 29, .register 26⟩⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 6 (.special .ctaidZ))⟩
  , ⟨none, .scalar (.product .low true .w32 7 (.register 6) (.register 5))⟩
  , ⟨none, .scalar (.shift false false .w32 8 (.register 7) (.immediate (.bits 32 eShift)))⟩
  , ⟨none, .scalar (.product .wide false .w32 30 (.register 8) (.immediate (.bits 32 4)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 31 (.register 29) (.register 30))⟩
  , ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 9, ⟨.register 31, 0⟩⟩⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w32 10 (.register 9) (.immediate (.bits 32 3)))⟩
  , ⟨none, .scalar (.shift false false .w32 11 (.register 9) (.immediate (.bits 32 2)))⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w32 12 (.register 11) (.immediate (.bits 32 3)))⟩
  , ⟨none, .scalar (.shift true false .w32 13 (.register 6) (.immediate (.bits 32 1)))⟩
  , ⟨none, .scalar (.product .wide false .w32 32 (.register 13) (.immediate (.bits 32 4)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 33 (.register 28) (.register 32))⟩
  , ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 14, ⟨.register 33, 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 15, ⟨.register 33, 4⟩⟩⟩
  , ⟨none, .scalar (.shift true false .w32 1 (.register 6) (.immediate (.bits 32 2)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 16 (.register 1) (.register 10))⟩
  , ⟨none, .scalar (.product .wide false .w32 34 (.register 16) (.immediate (.bits 32 4)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 35 (.register 27) (.register 34))⟩
  , ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 17, ⟨.register 35, 0⟩⟩⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 18 (.register 1) (.register 12))⟩
  , ⟨none, .scalar (.product .wide false .w32 36 (.register 18) (.immediate (.bits 32 4)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 37 (.register 27) (.register 36))⟩
  , ⟨none, .load ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, 19, ⟨.register 37, 0⟩⟩⟩
  , ⟨none, .scalar (.product .low true .w32 20 (.register 17) (.register 14))⟩
  , ⟨none, .scalar (.integerMad .low true .w32 4 (.register 19) (.register 15) (.register 20))⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 22, .register 23⟩⟩
  , ⟨none, .atomic ⟨.unsigned .w32, .global, ⟨.relaxed, some .gpu, .generic⟩, false, some 3, ⟨.register 22, 0⟩, .register 4, none, .add⟩⟩
  , ⟨none, .scalar .exit⟩ ]

def buggyProgram : List Instruction := sparseProgram 1
def fixedProgram : List Instruction := sparseProgram 4

def parameterByte (p : Params) (i : Fin 36) : SymbolicByte :=
  if h0 : i.val < 8 then
    integerBytes 8 (BitVec.ofNat 64 (p.base .inA)) ⟨i.val, h0⟩
  else if h1 : i.val < 16 then
    integerBytes 8 (BitVec.ofNat 64 (p.base .inB)) ⟨i.val - 8, by omega⟩
  else if h2 : i.val < 24 then
    integerBytes 8 (BitVec.ofNat 64 (p.base .inE)) ⟨i.val - 16, by omega⟩
  else if h3 : i.val < 32 then
    integerBytes 8 (BitVec.ofNat 64 (p.base .outC)) ⟨i.val - 24, by omega⟩
  else
    integerBytes 4 (BitVec.ofNat 32 p.gemmKSize) ⟨i.val - 32, by omega⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64, .b64, .b64, .b64, .b64, .b64⟩, []⟩, fun addr =>
      match addr.space with
      | .global 0 =>
          let off := addr.offset.toNat
          if p.base .inA ≤ off ∧ off < p.base .inA + Buffer.inA.bytes then
            some ⟨Buffer.inA.alloc, off - p.base .inA⟩
          else if p.base .inB ≤ off ∧ off < p.base .inB + Buffer.inB.bytes then
            some ⟨Buffer.inB.alloc, off - p.base .inB⟩
          else if p.base .inE ≤ off ∧ off < p.base .inE + Buffer.inE.bytes then
            some ⟨Buffer.inE.alloc, off - p.base .inE⟩
          else if p.base .outC ≤ off ∧ off < p.base .outC + Buffer.outC.bytes then
            some ⟨Buffer.outC.alloc, off - p.base .outC⟩
          else none
      | .kernelParam 0 0 =>
          if addr.offset.toNat < 36 then some ⟨4, addr.offset.toNat⟩ else none
      | _ => none,
    EntryParameters.imageOfBytes geometry.launch 36 (parameterByte p)⟩

def buggyKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨buggyProgram, geometry, profile, memory p, initial⟩

def fixedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨fixedProgram, geometry, profile, memory p, initial⟩

/-- 2:4 sparse metadata selectors decoded from packed 32-bit metadata word `m`. -/
def sel0 (m : Word32) : Fin 4 :=
  ⟨(m &&& 3#32).toNat, by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

def sel1 (m : Word32) : Fin 4 :=
  ⟨((m >>> 2) &&& 3#32).toNat, by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

/-- Partial 2:4 sparse dot product computed by Split-K CTA `k` using metadata word `m`. -/
def slicePartial (A : Fin 4 → Word32) (B : Fin 8 → Word32) (m : Word32) (k : Tid) : Word32 :=
  A ⟨2 * k.val, by omega⟩ * B ⟨4 * k.val + (sel0 m).val, by have := (sel0 m).isLt; omega⟩ +
  A ⟨2 * k.val + 1, by omega⟩ * B ⟨4 * k.val + (sel1 m).val, by have := (sel1 m).isLt; omega⟩

/-- Expected final accumulator `C[0]` after both Split-K slices accumulate atomically
(reading `E[0]` for slice 0 and `E[1]` for slice 1, invariant under inter-CTA RMW order). -/
def expectedC (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32) (cInit : Word32) : Word32 :=
  cInit + slicePartial A B (E ⟨0, by decide⟩) 0 + slicePartial A B (E ⟨1, by decide⟩) 1

structure Pre (p : Params) (initial : InitialMemory)
    (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32) (cInit : Word32) : Prop where
  gemmK : p.gemmKSize = 16
  noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64
  aligned : ∀ b : Buffer, p.base b % 4 = 0
  disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
    p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1
  parameterBytes : ∀ i : Fin 36, initial ⟨4, i.val⟩ = parameterByte p i
  inputA : ∀ j : Fin 4, ∀ i : Fin 4, initial ⟨0, 4 * j.val + i.val⟩ = integerBytes 4 (A j) i
  inputB : ∀ j : Fin 8, ∀ i : Fin 4, initial ⟨1, 4 * j.val + i.val⟩ = integerBytes 4 (B j) i
  inputE : ∀ j : Fin 16, ∀ i : Fin 4, initial ⟨2, 4 * j.val + i.val⟩ = integerBytes 4 (E j) i
  inputC : ∀ i : Fin 4, initial ⟨3, i.val⟩ = integerBytes 4 cInit i

def Post (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32) (cInit : Word32)
    (final : InitialMemory) : Prop :=
  ∀ i : Fin 4, final ⟨3, i.val⟩ = integerBytes 4 (expectedC A B E cInit) i

theorem memory_global_buffer (p : Params)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (buf : Buffer) (off : Nat) (hoff : off < buf.bytes) :
    (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.base buf + off)⟩ = some ⟨buf.alloc, off⟩ := by
  have hnw := noWrap buf
  have haddr : (BitVec.ofNat 64 (p.base buf + off)).toNat = p.base buf + off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hdisj : ∀ b2 : Buffer, b2 ≠ buf →
      ¬ (p.base b2 ≤ p.base buf + off ∧ p.base buf + off < p.base b2 + b2.bytes) := by
    intro b2 hne ⟨h1, h2⟩
    rcases disjoint buf b2 hne.symm with h | h <;> omega
  cases buf
  · simp only [memory]; rw [haddr, ite_eq_left (by omega)]; simp [Buffer.alloc]
  · have h0 := hdisj .inA (by decide)
    simp only [memory]; rw [haddr, ite_eq_right h0, ite_eq_left (by omega)]; simp [Buffer.alloc]
  · have h0 := hdisj .inA (by decide)
    have h1 := hdisj .inB (by decide)
    simp only [memory]; rw [haddr, ite_eq_right h0, ite_eq_right h1, ite_eq_left (by omega)]
    simp [Buffer.alloc]
  · have h0 := hdisj .inA (by decide)
    have h1 := hdisj .inB (by decide)
    have h2 := hdisj .inE (by decide)
    simp only [memory]
    rw [haddr, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega)]
    simp [Buffer.alloc]

def bufferSites (p : Params) (buf : Buffer) : List GlobalObservationSite :=
  (List.finRange buf.bytes).map fun i =>
    ⟨⟨.global 0, BitVec.ofNat 64 (p.base buf + i.val)⟩, ⟨buf.alloc, i.val⟩⟩

def observationSites (p : Params) : List GlobalObservationSite :=
  bufferSites p .inA ++ bufferSites p .inB ++ bufferSites p .inE ++ bufferSites p .outC

private theorem bufferSites_nodup (p : Params) (buf : Buffer) :
    ((bufferSites p buf).map GlobalObservationSite.physical).Nodup := by
  simp only [bufferSites, List.map_map, Function.comp_def]
  exact (List.nodup_finRange _).map (fun a b h => Fin.ext (by injection h))

def observationDomain (p : Params)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1) :
    GlobalObservationDomain (memory p).layout where
  sites := observationSites p
  global := by
    intro site hs
    simp only [observationSites, bufferSites, List.mem_append, List.mem_map] at hs
    rcases hs with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> exact ⟨0, rfl⟩
  resolved := by
    intro site hs
    simp only [observationSites, bufferSites, List.mem_append, List.mem_map] at hs
    rcases hs with (((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩)
    · exact memory_global_buffer p noWrap disjoint .inA i.val i.isLt
    · exact memory_global_buffer p noWrap disjoint .inB i.val i.isLt
    · exact memory_global_buffer p noWrap disjoint .inE i.val i.isLt
    · exact memory_global_buffer p noWrap disjoint .outC i.val i.isLt
  unique := by
    simp only [observationSites, List.map_append]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨bufferSites_nodup p .inA, bufferSites_nodup p .inB, ?_⟩,
      bufferSites_nodup p .inE, ?_⟩, bufferSites_nodup p .outC, ?_⟩
    · intro x hx y hy hxy
      simp only [bufferSites, List.mem_map, List.mem_finRange, true_and] at hx hy
      rcases hx with ⟨_, ⟨_, rfl⟩, rfl⟩; rcases hy with ⟨_, ⟨_, rfl⟩, rfl⟩; cases hxy
    · intro x hx y hy hxy
      simp only [List.mem_append, bufferSites, List.mem_map, List.mem_finRange, true_and] at hx hy
      rcases hy with ⟨_, ⟨_, rfl⟩, rfl⟩
      rcases hx with ⟨_, ⟨_, rfl⟩, rfl⟩ | ⟨_, ⟨_, rfl⟩, rfl⟩ <;> cases hxy
    · intro x hx y hy hxy
      simp only [List.mem_append, bufferSites, List.mem_map, List.mem_finRange, true_and] at hx hy
      rcases hy with ⟨_, ⟨_, rfl⟩, rfl⟩
      rcases hx with (⟨_, ⟨_, rfl⟩, rfl⟩ | ⟨_, ⟨_, rfl⟩, rfl⟩) | ⟨_, ⟨_, rfl⟩, rfl⟩ <;> cases hxy
  covers := by
    intro device offset byte hlay
    cases device with
    | zero =>
      simp only [memory] at hlay
      split_ifs at hlay with hA hB hE hC
      · injection hlay with hbyte; subst hbyte
        apply List.mem_map.mpr
        refine ⟨⟨⟨.global 0, BitVec.ofNat 64 (p.base .inA + (offset.toNat - p.base .inA))⟩,
            ⟨Buffer.inA.alloc, offset.toNat - p.base .inA⟩⟩, ?_, rfl⟩
        simp only [observationSites, bufferSites, List.mem_append, List.mem_map]
        left; left; left
        exact ⟨⟨offset.toNat - p.base .inA, by omega⟩, List.mem_finRange _, rfl⟩
      · injection hlay with hbyte; subst hbyte
        apply List.mem_map.mpr
        refine ⟨⟨⟨.global 0, BitVec.ofNat 64 (p.base .inB + (offset.toNat - p.base .inB))⟩,
            ⟨Buffer.inB.alloc, offset.toNat - p.base .inB⟩⟩, ?_, rfl⟩
        simp only [observationSites, bufferSites, List.mem_append, List.mem_map]
        left; left; right
        exact ⟨⟨offset.toNat - p.base .inB, by omega⟩, List.mem_finRange _, rfl⟩
      · injection hlay with hbyte; subst hbyte
        apply List.mem_map.mpr
        refine ⟨⟨⟨.global 0, BitVec.ofNat 64 (p.base .inE + (offset.toNat - p.base .inE))⟩,
            ⟨Buffer.inE.alloc, offset.toNat - p.base .inE⟩⟩, ?_, rfl⟩
        simp only [observationSites, bufferSites, List.mem_append, List.mem_map]
        left; right
        exact ⟨⟨offset.toNat - p.base .inE, by omega⟩, List.mem_finRange _, rfl⟩
      · injection hlay with hbyte; subst hbyte
        apply List.mem_map.mpr
        refine ⟨⟨⟨.global 0, BitVec.ofNat 64 (p.base .outC + (offset.toNat - p.base .outC))⟩,
            ⟨Buffer.outC.alloc, offset.toNat - p.base .outC⟩⟩, ?_, rfl⟩
        simp only [observationSites, bufferSites, List.mem_append, List.mem_map]
        right
        exact ⟨⟨offset.toNat - p.base .outC, by omega⟩, List.mem_finRange _, rfl⟩
    | succ d => simp [memory] at hlay

def demoParams : Params :=
  { base := fun
      | .inA  => 0x1000
      | .inB  => 0x2000
      | .inE  => 0x3000
      | .outC => 0x4000
    gemmKSize := 16 }

def initialFor (p : Params) (A : Fin 4 → Word32) (B : Fin 8 → Word32)
    (E : Fin 16 → Word32) (cInit : Word32) (bg : InitialMemory) : InitialMemory :=
  fun byte =>
    if h : byte.allocation = 4 ∧ byte.offset < 36 then
      parameterByte p ⟨byte.offset, h.2⟩
    else if h : byte.allocation = 0 ∧ byte.offset < 16 then
      integerBytes 4 (A ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, by omega⟩
    else if h : byte.allocation = 1 ∧ byte.offset < 32 then
      integerBytes 4 (B ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, by omega⟩
    else if h : byte.allocation = 2 ∧ byte.offset < 64 then
      integerBytes 4 (E ⟨byte.offset / 4, by omega⟩) ⟨byte.offset % 4, by omega⟩
    else if h : byte.allocation = 3 ∧ byte.offset < 4 then
      integerBytes 4 cInit ⟨byte.offset, h.2⟩
    else bg byte

theorem pre_initialFor (p : Params) (A : Fin 4 → Word32) (B : Fin 8 → Word32)
    (E : Fin 16 → Word32) (cInit : Word32) (bg : InitialMemory)
    (hK : p.gemmKSize = 16)
    (hNW : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (hAl : ∀ b : Buffer, p.base b % 4 = 0)
    (hDisj : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1) :
    Pre p (initialFor p A B E cInit bg) A B E cInit where
  gemmK := hK
  noWrap := hNW
  aligned := hAl
  disjoint := hDisj
  parameterBytes := by
    intro i; simp [initialFor, i.isLt]
  inputA := by
    intro j i
    have hlt : 4 * j.val + i.val < 16 := by omega
    have hdiv : (4 * j.val + i.val) / 4 = j.val := by omega
    have hmod : (4 * j.val + i.val) % 4 = i.val := by omega
    simp [initialFor, hlt, hdiv, hmod]
  inputB := by
    intro j i
    have hlt : 4 * j.val + i.val < 32 := by omega
    have hdiv : (4 * j.val + i.val) / 4 = j.val := by omega
    have hmod : (4 * j.val + i.val) % 4 = i.val := by omega
    simp [initialFor, hlt, hdiv, hmod]
  inputE := by
    intro j i
    have hlt : 4 * j.val + i.val < 64 := by omega
    have hdiv : (4 * j.val + i.val) / 4 = j.val := by omega
    have hmod : (4 * j.val + i.val) % 4 = i.val := by omega
    simp [initialFor, hlt, hdiv, hmod]
  inputC := by
    intro i; simp [initialFor, i.isLt]

theorem pre_satisfiable (A : Fin 4 → Word32) (B : Fin 8 → Word32)
    (E : Fin 16 → Word32) (cInit : Word32) :
    ∃ p initial, Pre p initial A B E cInit := by
  refine ⟨demoParams, initialFor demoParams A B E cInit (fun _ => .bits 0),
    pre_initialFor demoParams A B E cInit (fun _ => .bits 0) rfl ?_ ?_ ?_⟩
  · intro b; cases b <;> decide
  · intro b; cases b <;> decide
  · intro b1 b2 hne; cases b1 <;> cases b2 <;> simp at hne <;> decide

end Cutlass.Bug0050SparseSplitK
