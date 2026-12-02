import Common.PTX
import Frontend.Parameters

namespace ScalarMatmul
open PTX.Model
abbrev Word := BitVec 32

structure Params where
  launch : LaunchId
  gridCols : Nat
  gridRows : Nat
  blockCols : Nat
  blockRows : Nat
  m : Word
  n : Word
  k : Word
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  deriving Repr

inductive Buffer where
  | a | b | c
  deriving DecidableEq, Repr

def Params.pointer (p : Params) : Buffer → BitVec 64
  | .a => p.a | .b => p.b | .c => p.c

def Params.elements (p : Params) : Buffer → Nat
  | .a => p.m.toNat*p.k.toNat
  | .b => p.k.toNat*p.n.toNat
  | .c => p.m.toNat*p.n.toNat

def allocation : Buffer → Nat
  | .a => 0 | .b => 1 | .c => 2

def geometry (p : Params) : LaunchGeometry :=
  ⟨p.launch,⟨p.gridCols,p.gridRows,1⟩,⟨p.blockCols,p.blockRows,1⟩,⟨1,1,1⟩⟩

def row (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  thread.block.y.val*p.blockRows+thread.localThread.y.val

def col (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  thread.block.x.val*p.blockCols+thread.localThread.x.val

abbrev Matrix (rows cols : Nat) := Fin rows → Fin cols → ℝ

noncomputable def matrixByte (rows cols : Nat) (matrix : Matrix rows cols)
    (offset : Fin (4*(rows*cols))) : SymbolicByte :=
  let cell := offset.val/4
  have cellLt : cell<rows*cols := by dsimp [cell];omega
  have colsPositive : 0<cols := by
    by_contra h
    have hz : cols=0 := by omega
    simp [hz] at cellLt
  let r : Fin rows := ⟨cell/cols,(Nat.div_lt_iff_lt_mul colsPositive).mpr cellLt⟩
  let c : Fin cols := ⟨cell%cols,Nat.mod_lt _ colsPositive⟩
  realBytes .f32 (matrix r c) ⟨offset.val%4,by change offset.val%4<4;omega⟩

def parameterSymbols : List PTX.Model.Source.AddressSymbol :=
  [⟨"A",64,0⟩,⟨"B",64,8⟩,⟨"C",64,16⟩,⟨"M",64,24⟩,⟨"N",64,28⟩,⟨"K",64,32⟩]

def parameterByte (p : Params) (i : Fin 36) : SymbolicByte :=
  if ha : i.val<8 then integerBytes 8 p.a ⟨i.val,ha⟩
  else if hb : i.val<16 then integerBytes 8 p.b ⟨i.val-8,by omega⟩
  else if hc : i.val<24 then integerBytes 8 p.c ⟨i.val-16,by omega⟩
  else if hm : i.val<28 then integerBytes 4 p.m ⟨i.val-24,by omega⟩
  else if hn : i.val<32 then integerBytes 4 p.n ⟨i.val-28,by omega⟩
  else integerBytes 4 p.k ⟨i.val-32,by omega⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun address =>
    match address.space with
    | .global device =>
      if device=p.launch.device then
        if p.a.toNat≤address.offset.toNat ∧ address.offset.toNat<p.a.toNat+4*p.elements .a then
          some ⟨0,address.offset.toNat-p.a.toNat⟩
        else if p.b.toNat≤address.offset.toNat ∧ address.offset.toNat<p.b.toNat+4*p.elements .b then
          some ⟨1,address.offset.toNat-p.b.toNat⟩
        else if p.c.toNat≤address.offset.toNat ∧ address.offset.toNat<p.c.toNat+4*p.elements .c then
          some ⟨2,address.offset.toNat-p.c.toNat⟩
        else none
      else none
    | .kernelParam device grid =>
      if device=p.launch.device ∧ grid=p.launch.grid ∧ address.offset.toNat<40 then
        some ⟨3,address.offset.toNat⟩ else none
    | _ => none⟩

structure Pre (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) : Prop where
  geometry : (geometry p).structuralValidity
  rowCoverage : p.m.toNat≤p.gridRows*p.blockRows
  colCoverage : p.n.toNat≤p.gridCols*p.blockCols
  rowNoWrap : p.gridRows*p.blockRows≤2^32
  colNoWrap : p.gridCols*p.blockCols≤2^32
  aligned : ∀ buffer,(p.pointer buffer).toNat%4=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.elements buffer≤2^64
  disjoint : ∀ first second,first≠second →
    (p.pointer first).toNat+4*p.elements first≤(p.pointer second).toNat ∨
    (p.pointer second).toNat+4*p.elements second≤(p.pointer first).toNat
  parameterBytes : ∀ i : Fin 36,initial ⟨3,i.val⟩=parameterByte p i
  inputA : ∀ i : Fin (4*(p.m.toNat*p.k.toNat)),
    initial ⟨0,i.val⟩=matrixByte p.m.toNat p.k.toNat a i
  inputB : ∀ i : Fin (4*(p.k.toNat*p.n.toNat)),
    initial ⟨1,i.val⟩=matrixByte p.k.toNat p.n.toNat b i

noncomputable def product (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) : Matrix p.m.toNat p.n.toNat :=
  fun r c => ∑ j : Fin p.k.toNat,a r j*b j c

noncomputable def Post (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (final : InitialMemory) : Prop :=
  ∀ i : Fin (4*(p.m.toNat*p.n.toNat)),
    final ⟨2,i.val⟩=matrixByte p.m.toNat p.n.toNat (product p a b) i

noncomputable def initialFor (p : Params)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (other : InitialMemory) : InitialMemory := fun byte =>
  if byte.allocation=0 then
    if h : byte.offset<4*(p.m.toNat*p.k.toNat) then
      matrixByte p.m.toNat p.k.toNat a ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=1 then
    if h : byte.offset<4*(p.k.toNat*p.n.toNat) then
      matrixByte p.k.toNat p.n.toNat b ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=3 then
    if h : byte.offset<36 then parameterByte p ⟨byte.offset,h⟩ else other byte
  else other byte

def demoParams : Params := ⟨⟨0,0⟩,1,1,3,2,2,3,2,4096,8192,12288⟩
def zeroInnerParams : Params := {demoParams with k := 0}


def outputThread (p : Params) (hrp : 0<p.blockRows) (hcp : 0<p.blockCols)
    (hr : p.m.toNat≤p.gridRows*p.blockRows) (hc : p.n.toNat≤p.gridCols*p.blockCols)
    (r : Fin p.m.toNat) (c : Fin p.n.toNat) : ThreadCoord (geometry p) :=
  ⟨⟨⟨c.val/p.blockCols,(Nat.div_lt_iff_lt_mul hcp).mpr (lt_of_lt_of_le c.isLt hc)⟩,
     ⟨r.val/p.blockRows,(Nat.div_lt_iff_lt_mul hrp).mpr (lt_of_lt_of_le r.isLt hr)⟩,
     ⟨0,by change 0<1;decide⟩⟩,
   ⟨⟨c.val%p.blockCols,Nat.mod_lt _ hcp⟩,
     ⟨r.val%p.blockRows,Nat.mod_lt _ hrp⟩,
     ⟨0,by change 0<1;decide⟩⟩⟩


/-- Mathematical invariant of the source loop, not a replacement evaluator.
At iteration j, the actual accumulator must equal this prefix sum. -/
noncomputable def partialProduct (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (r : Fin p.m.toNat) (c : Fin p.n.toNat)
    (j : Nat) : ℝ :=
  ∑ i ∈ Finset.range j,if h : i<p.k.toNat then a r ⟨i,h⟩*b ⟨i,h⟩ c else 0



def paramLoad (type : ScalarType) (dst offset : Nat) : Instruction :=
  ⟨none,.load ⟨type,.param,⟨.weak,none,.generic⟩,dst,
    ⟨.immediate (.bits 64 (BitVec.ofNat 64 offset)),0⟩⟩⟩

/-- The source's 42 instructions, including six actual parameter loads,
2-D thread mapping, the K=0 guard, the loop and the actual C store. -/
def program : List Instruction :=
  [paramLoad (.unsigned .w64) 10 0,
   paramLoad (.unsigned .w64) 11 8,
   paramLoad (.unsigned .w64) 12 16,
   paramLoad (.unsigned .w32) 1 24,
   paramLoad (.unsigned .w32) 2 28,
   paramLoad (.unsigned .w32) 3 32,
   ⟨none,.scalar (.move (.unsigned .w32) 4 (.special .ctaidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 5 (.special .ntidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 6 (.special .tidX))⟩,
   ⟨none,.scalar (.integerMad .low false .w32 7 (.register 4) (.register 5) (.register 6))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 4 (.special .ctaidY))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 5 (.special .ntidY))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 6 (.special .tidY))⟩,
   ⟨none,.scalar (.integerMad .low false .w32 8 (.register 4) (.register 5) (.register 6))⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 8) (.register 1) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 41)⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 2) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 41)⟩,
   ⟨none,.scalar (.move (.float .f32) 18 (.immediate (.real .f32 0)))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 9 (.immediate (.bits 32 0)))⟩,
   ⟨none,.scalar (.product .wide false .w32 13 (.register 8) (.register 3))⟩,
   ⟨none,.scalar (.product .low false .w64 13 (.register 13) (.immediate (.bits 64 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 14 (.register 10) (.register 13))⟩,
   ⟨none,.scalar (.product .wide false .w32 13 (.register 7) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 15 (.register 11) (.register 13))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 16 (.register 2))⟩,
   ⟨none,.scalar (.product .low false .w64 16 (.register 16) (.immediate (.bits 64 4)))⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 9) (.register 3) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 36)⟩,
   ⟨none,.load ⟨.float .f32,.global,⟨.weak,none,.generic⟩,19,⟨.register 14,0⟩⟩⟩,
   ⟨none,.load ⟨.float .f32,.global,⟨.weak,none,.generic⟩,20,⟨.register 15,0⟩⟩⟩,
   ⟨none,.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 18
     (.register 19) (.register 20) (.register 18))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 14 (.register 14) (.immediate (.bits 64 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 15 (.register 15) (.register 16))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 9 (.register 9) (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.branch 27)⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 17 (.register 8))⟩,
   ⟨none,.scalar (.product .low false .w64 17 (.register 17) (.register 16))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 17 (.register 17) (.register 13))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 17 (.register 12) (.register 17))⟩,
   ⟨none,.store ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 18,⟨.register 17,0⟩⟩⟩,
   ⟨none,.scalar .exit⟩]

def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry p,profile,memory p,initial⟩

end ScalarMatmul
