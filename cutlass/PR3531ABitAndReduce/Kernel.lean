import Common.Proof
import Frontend.Parameters
import cutlass.PR3531ABitAndReduce.BuggyPtx
import cutlass.PR3531ABitAndReduce.FixedPtx

namespace Cutlass.PR3531ABitAndReduce
open PTX.Model

abbrev Word64 := BitVec 64
abbrev Word32 := BitVec 32
abbrev Byte8 := BitVec 8

/-- Number of packed bytes covering `nBits` bits (`⌈nBits / 8⌉`). -/
def nBytes (nBits : Nat) : Nat := (nBits + 7) / 8

structure Params where
  ptrPtr : Nat
  nBits : Nat
  outPtr : Nat
  deriving DecidableEq, Repr

def geometry : LaunchGeometry := ⟨⟨0, 0⟩, ⟨1, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 1, 1⟩⟩

def coord0 : ThreadCoord geometry :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

def thread0 : ThreadId := geometry.threadId coord0

def buggyAddressSymbols : List PTX.Model.Source.AddressSymbol :=
  [ ⟨"bit_and_reduce_buggy_param_0", 64, 0⟩
  , ⟨"bit_and_reduce_buggy_param_1", 64, 8⟩
  , ⟨"bit_and_reduce_buggy_param_2", 64, 16⟩ ]

def fixedAddressSymbols : List PTX.Model.Source.AddressSymbol :=
  [ ⟨"bit_and_reduce_fixed_param_0", 64, 0⟩
  , ⟨"bit_and_reduce_fixed_param_1", 64, 8⟩
  , ⟨"bit_and_reduce_fixed_param_2", 64, 16⟩ ]

def buggyProgram : List Instruction :=
  [ ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 27, ⟨.immediate (.bits 64 0), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, 17, ⟨.immediate (.bits 64 8), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 28, ⟨.immediate (.bits 64 16), 0⟩⟩⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 18 (.register 17) (.immediate (.bits 32 7)))⟩
  , ⟨none, .scalar (.shift false false .w32 12 (.register 18) (.immediate (.bits 32 3)))⟩
  , ⟨none, .scalar (.compare .eq (.signed .w32) 1 none (.register 12) (.immediate (.bits 32 0)) none)⟩
  , ⟨none, .scalar (.move (.unsigned .w16) 10 (.immediate (.bits 16 1)))⟩
  , ⟨some ⟨1, false⟩, .scalar (.branch 20)⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 30, .register 27⟩⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 21 (.immediate (.bits 32 0)))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 22 (.register 21))⟩
  , ⟨none, .registerMemory (.load ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, 9, ⟨.register 30, 0⟩⟩, 16⟩)⟩
  , ⟨none, .scalar (.compare .eq (.signed .w16) 2 none (.register 9) (.immediate (.bits 16 0)) none)⟩
  , ⟨none, .scalar (.select (.raw .w32) 22 (.immediate (.bits 32 1)) (.register 22) ⟨2, false⟩)⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 30 (.register 30) (.immediate (.bits 64 1)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 21 (.register 21) (.immediate (.bits 32 1)))⟩
  , ⟨none, .scalar (.compare .lt (.unsigned .w32) 3 none (.register 21) (.register 12) none)⟩
  , ⟨some ⟨3, false⟩, .scalar (.branch 11)⟩
  , ⟨none, .scalar (.compare .eq (.signed .w32) 4 none (.register 22) (.immediate (.bits 32 0)) none)⟩
  , ⟨none, .scalar (.select (.unsigned .w16) 10 (.immediate (.bits 16 1)) (.immediate (.bits 16 0)) ⟨4, false⟩)⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 29, .register 28⟩⟩
  , ⟨none, .registerMemory (.store ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, .register 10, ⟨.register 29, 0⟩⟩, 16⟩)⟩
  , ⟨none, .scalar .exit⟩ ]

def fixedProgram : List Instruction :=
  [ ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 36, ⟨.immediate (.bits 64 0), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w32, .param, ⟨.weak, none, .generic⟩, 19, ⟨.immediate (.bits 64 8), 0⟩⟩⟩
  , ⟨none, .load ⟨.unsigned .w64, .param, ⟨.weak, none, .generic⟩, 35, ⟨.immediate (.bits 64 16), 0⟩⟩⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 32, .register 36⟩⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w32 9 (.register 19) (.immediate (.bits 32 7)))⟩
  , ⟨none, .scalar (.shift false false .w32 10 (.register 19) (.immediate (.bits 32 3)))⟩
  , ⟨none, .scalar (.compare .eq (.signed .w32) 1 none (.register 10) (.immediate (.bits 32 0)) none)⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 29 (.immediate (.bits 32 1)))⟩
  , ⟨some ⟨1, false⟩, .scalar (.branch 19)⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 29 (.immediate (.bits 32 1)))⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 27 (.immediate (.bits 32 0)))⟩
  , ⟨none, .scalar (.move (.unsigned .w64) 40 (.register 32))⟩
  , ⟨none, .registerMemory (.load ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, 7, ⟨.register 40, 0⟩⟩, 16⟩)⟩
  , ⟨none, .scalar (.compare .eq (.signed .w16) 2 none (.register 7) (.immediate (.bits 16 255)) none)⟩
  , ⟨none, .scalar (.select (.raw .w32) 29 (.register 29) (.immediate (.bits 32 0)) ⟨2, false⟩)⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 40 (.register 40) (.immediate (.bits 64 1)))⟩
  , ⟨none, .scalar (.integerBinary .add true .w32 27 (.register 27) (.immediate (.bits 32 1)))⟩
  , ⟨none, .scalar (.compare .lt (.unsigned .w32) 3 none (.register 27) (.register 10) none)⟩
  , ⟨some ⟨3, false⟩, .scalar (.branch 12)⟩
  , ⟨none, .scalar (.compare .eq (.signed .w32) 4 none (.register 9) (.immediate (.bits 32 0)) none)⟩
  , ⟨some ⟨4, false⟩, .scalar (.branch 30)⟩
  , ⟨none, .scalar (.move (.unsigned .w32) 22 (.immediate (.bits 32 4294967295)))⟩
  , ⟨none, .scalar (.shift true false .w32 23 (.register 22) (.register 9))⟩
  , ⟨none, .scalar (.integerUnary .bitNot .w32 24 (.register 23))⟩
  , ⟨none, .scalar (.integerConvert ⟨false, .w32, false, .w64⟩ 37 (.register 10))⟩
  , ⟨none, .scalar (.integerBinary .add true .w64 38 (.register 32) (.register 37))⟩
  , ⟨none, .registerMemory (.load ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, 25, ⟨.register 38, 0⟩⟩, 32⟩)⟩
  , ⟨none, .scalar (.integerBinary .bitAnd false .w32 26 (.register 25) (.register 24))⟩
  , ⟨none, .scalar (.compare .eq (.signed .w32) 5 none (.register 26) (.register 24) none)⟩
  , ⟨none, .scalar (.select (.raw .w32) 29 (.register 29) (.immediate (.bits 32 0)) ⟨5, false⟩)⟩
  , ⟨none, .addressConversion ⟨.fromGeneric, .global, .b64, 39, .register 35⟩⟩
  , ⟨none, .registerMemory (.store ⟨⟨.unsigned .w8, .global, ⟨.weak, none, .generic⟩, .register 29, ⟨.register 39, 0⟩⟩, 32⟩)⟩
  , ⟨none, .scalar .exit⟩ ]

/-- Parameter bank (24 bytes):
- `[0..7]`: `ptr : u64`
- `[8..11]`: `N : u32`
- `[12..15]`: ABI alignment padding (`0`)
- `[16..23]`: `out : u64` -/
def parameterByte (p : Params) (i : Fin 24) : SymbolicByte :=
  if h0 : i.val < 8 then
    integerBytes 8 (BitVec.ofNat 64 p.ptrPtr) ⟨i.val, h0⟩
  else if h1 : i.val < 12 then
    integerBytes 4 (BitVec.ofNat 32 p.nBits) ⟨i.val - 8, by omega⟩
  else if h2 : i.val < 16 then
    .bits 0
  else
    integerBytes 8 (BitVec.ofNat 64 p.outPtr) ⟨i.val - 16, by omega⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64, .b64, .b64, .b64, .b64, .b64⟩, []⟩, fun address =>
    match address.space with
    | .global 0 =>
      if p.ptrPtr ≤ address.offset.toNat ∧ address.offset.toNat < p.ptrPtr + nBytes p.nBits then
        some ⟨0, address.offset.toNat - p.ptrPtr⟩
      else if p.outPtr ≤ address.offset.toNat ∧ address.offset.toNat < p.outPtr + 1 then
        some ⟨1, address.offset.toNat - p.outPtr⟩
      else none
    | .kernelParam 0 0 =>
      if address.offset.toNat < 24 then some ⟨2, address.offset.toNat⟩ else none
    | _ => none,
    EntryParameters.imageOfBytes geometry.launch 24 (parameterByte p)⟩

@[simp] theorem memory_windows (p : Params) : (memory p).addressing.windows = [] := rfl

def buggyKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨buggyProgram, geometry, profile, memory p, initial⟩

def fixedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨fixedProgram, geometry, profile, memory p, initial⟩

/-- Mathematical bit-level AND reduction over all `N` packed bits in `data`:
true iff for every bit index `0 ≤ i < N`, bit `i % 8` of byte `data (i / 8)` is `1`.
Padding bits at indices `≥ N` in the final byte are ignored. -/
def allBitsSet (N : Nat) (data : Nat → Byte8) : Bool :=
  decide (∀ i : Fin N, (data (i.val / 8)).getLsbD (i.val % 8) = true)

/-- Precondition for arbitrary runtime bit count `p.nBits` (`1 ≤ N` and `N + 7 < 2^32`)
and arbitrary packed byte contents `data`. -/
structure Pre (p : Params) (initial : InitialMemory) (data : Nat → Byte8) : Prop where
  nPos : 1 ≤ p.nBits
  nBound : p.nBits + 7 < 2^32
  ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64
  outNoWrap : p.outPtr + 1 ≤ 2^64
  disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr
  parameterBytes : ∀ i : Fin 24, initial ⟨2, i.val⟩ = parameterByte p i
  inputBytes : ∀ k, k < nBytes p.nBits → initial ⟨0, k⟩ = .bits (data k)

/-- Exact bit-level postcondition on final observed memory:
`out[0]` holds byte `1` iff every one of the first `p.nBits` packed bits is `1`, else `0`. -/
def Post (p : Params) (data : Nat → Byte8) (final : InitialMemory) : Prop :=
  final ⟨1, 0⟩ = .bits (if allBitsSet p.nBits data then 1#8 else 0#8)

def demoParams (nBits : Nat) : Params := ⟨0x1000, nBits, 0x100000⟩

def initialFor (p : Params) (data : Nat → Byte8) (other : InitialMemory) : InitialMemory :=
  fun byte =>
    if h2 : byte.allocation = 2 ∧ byte.offset < 24 then
      parameterByte p ⟨byte.offset, h2.2⟩
    else if byte.allocation = 0 ∧ byte.offset < nBytes p.nBits then
      .bits (data byte.offset)
    else other byte

theorem pre_initialFor (p : Params) (data : Nat → Byte8) (other : InitialMemory)
    (nPos : 1 ≤ p.nBits) (nBound : p.nBits + 7 < 2^32)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr) :
    Pre p (initialFor p data other) data := by
  refine ⟨nPos, nBound, ptrNoWrap, outNoWrap, disjoint, ?_, ?_⟩
  · intro i
    dsimp only [initialFor]
    rw [dite_eq_left (by exact ⟨rfl, i.isLt⟩)]
  · intro k hk
    dsimp only [initialFor]
    rw [dite_eq_right (by simp), ite_eq_left (by exact ⟨rfl, hk⟩)]

theorem pre_satisfiable (nBits : Nat) (h1 : 1 ≤ nBits) (h2 : nBits ≤ 65536) (data : Nat → Byte8) :
    ∃ p initial, p.nBits = nBits ∧ Pre p initial data := by
  refine ⟨demoParams nBits, initialFor (demoParams nBits) data (fun _ => .bits 0), rfl, ?_⟩
  apply pre_initialFor
  · exact h1
  · dsimp [demoParams]; omega
  · dsimp [demoParams, nBytes]; omega
  · dsimp [demoParams]; omega
  · left; dsimp [demoParams, nBytes]; omega

theorem memory_global_inArr (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (k : Nat) (hk : k < nBytes p.nBits) :
    (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.ptrPtr + k)⟩ = some ⟨0, k⟩ := by
  have haddr : (BitVec.ofNat 64 (p.ptrPtr + k)).toNat = p.ptrPtr + k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [memory]
  rw [haddr, ite_eq_left (by omega)]
  simp

theorem memory_global_outRes (p : Params) (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr) :
    (memory p).layout ⟨.global 0, BitVec.ofNat 64 p.outPtr⟩ = some ⟨1, 0⟩ := by
  have haddr : (BitVec.ofNat 64 p.outPtr).toNat = p.outPtr := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnot0 : ¬(p.ptrPtr ≤ p.outPtr ∧ p.outPtr < p.ptrPtr + nBytes p.nBits) := by omega
  simp only [memory]
  rw [haddr, ite_eq_right hnot0, ite_eq_left (by omega)]
  simp

def observationSites (p : Params) : List GlobalObservationSite :=
  ((List.finRange (nBytes p.nBits)).map fun o =>
    ⟨⟨.global 0, BitVec.ofNat 64 (p.ptrPtr + o.val)⟩, ⟨0, o.val⟩⟩) ++
  [⟨⟨.global 0, BitVec.ofNat 64 p.outPtr⟩, ⟨1, 0⟩⟩]

def observationDomain (p : Params)
    (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr) :
    GlobalObservationDomain (memory p).layout where
  sites := observationSites p
  global := by
    intro site hs
    simp only [observationSites, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hs
    rcases hs with ⟨_, rfl⟩ | rfl <;> exact ⟨0, rfl⟩
  resolved := by
    intro site hs
    simp only [observationSites, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hs
    rcases hs with ⟨o, rfl⟩ | rfl
    · exact memory_global_inArr p ptrNoWrap o.val o.isLt
    · exact memory_global_outRes p outNoWrap disjoint
  unique := by
    simp only [observationSites, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · exact (List.nodup_finRange _).map (fun a b h => Fin.ext (by injection h))
    · intro x hx y hy hxy
      simp only [List.mem_map, List.mem_finRange, true_and] at hx
      simp only [List.mem_singleton] at hy
      rcases hx with ⟨_, rfl⟩
      subst hy; cases hxy
  covers := by
    intro device offset byte hlay
    simp only [observationSites, List.mem_map]
    refine ⟨⟨⟨.global device, offset⟩, byte⟩, ?_, rfl⟩
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
    cases device with
    | zero =>
      simp only [memory] at hlay
      split_ifs at hlay with h0 h1
      · cases hlay
        left
        refine ⟨⟨offset.toNat - p.ptrPtr, by omega⟩, ?_⟩
        simp only [GlobalObservationSite.mk.injEq, ByteAddress.mk.injEq, true_and, and_true]
        apply BitVec.eq_of_toNat_eq
        have := offset.isLt
        simp only [BitVec.toNat_ofNat]; omega
      · cases hlay
        right
        have hoff : offset.toNat = p.outPtr := by omega
        simp only [GlobalObservationSite.mk.injEq, ByteAddress.mk.injEq, PhysicalByte.mk.injEq,
          true_and]
        refine ⟨?_, by omega⟩
        apply BitVec.eq_of_toNat_eq
        have := offset.isLt
        simp only [BitVec.toNat_ofNat]; omega
    | succ _ =>
      simp [memory] at hlay

end Cutlass.PR3531ABitAndReduce
