import Common.PTX.Syntax.Admission
import Common.PTX.Observation.Observation
import Frontend.MatrixContext
import Kernels.AmpereTiledMatmul.Ptx

namespace AmpereTiledMatmul
open PTX.Model
abbrev Word := BitVec 32
abbrev Matrix (rows cols : Nat) := Fin rows → Fin cols → ℝ

structure Params where
  launch : LaunchId
  grid : Word
  warps : Nat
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
  | .a=>p.a | .b=>p.b | .c=>p.c

def Params.elements (p : Params) : Buffer → Nat
  | .a=>p.m.toNat*p.k.toNat
  | .b=>p.k.toNat*p.n.toNat
  | .c=>p.m.toNat*p.n.toNat

def Buffer.bytes : Buffer → Nat
  | .a | .b=>2 | .c=>4

def geometry (p : Params) : LaunchGeometry :=
  ⟨p.launch,⟨p.grid.toNat,1,1⟩,⟨32*p.warps,1,1⟩,⟨1,1,1⟩⟩

def tileCount (p : Params) : Nat := (p.m.toNat/16)*(p.n.toNat/8)

def warpRank (p : Params) (t : ThreadCoord (geometry p)) : Nat := t.localThread.x.val/32
def tileIndex (p : Params) (t : ThreadCoord (geometry p)) : Nat :=
  t.block.x.val*p.warps+warpRank p t

def parameterSymbols : List Source.AddressSymbol :=
  [⟨"A",64,0⟩,⟨"B",64,8⟩,⟨"C",64,16⟩,
   ⟨"M",64,24⟩,⟨"N",64,28⟩,⟨"K",64,32⟩,⟨"tiles",32,0⟩]

/-- The raw b16 ldmatrix interpretation is explicit f16 metadata, not an
oracle matrix or a postcondition supplied to the parser. -/
noncomputable def decodedProgram : Source.M (List Instruction) :=
  Source.decodeFlatEntryBodyWithModel Kernels.AmpereTiledMatmul.Source.sourceFunction0
    parameterSymbols ⟨some .f16⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem decoding_succeeds : decodedProgram.toOption.isSome=true := by rfl

/-- The complete independent PTX reconstruction. Source correspondence is
checked by Lean; the generator is not trusted for semantics. -/
def program : List Instruction :=
  [⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,25,⟨.immediate (.bits 64 0),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,26,⟨.immediate (.bits 64 8),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,27,⟨.immediate (.bits 64 16),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w32,.param,⟨.weak,none,.generic⟩,1,⟨.immediate (.bits 64 24),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w32,.param,⟨.weak,none,.generic⟩,2,⟨.immediate (.bits 64 28),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w32,.param,⟨.weak,none,.generic⟩,3,⟨.immediate (.bits 64 32),0⟩⟩⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 4 (.special .tidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 5 (.special .ctaidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 6 (.special .ntidX))⟩,
   ⟨none,.scalar (.integerBinary .bitAnd false .w32 7 (.register 4) (.immediate (.bits 32 31)))⟩,
   ⟨none,.scalar (.shift false false .w32 8 (.register 4) (.immediate (.bits 32 5)))⟩,
   ⟨none,.scalar (.shift false false .w32 9 (.register 6) (.immediate (.bits 32 5)))⟩,
   ⟨none,.scalar (.shift false false .w32 10 (.register 1) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.shift false false .w32 11 (.register 2) (.immediate (.bits 32 3)))⟩,
   ⟨none,.scalar (.product .wide false .w32 28 (.register 5) (.register 9))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 29 (.register 8))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 28 (.register 28) (.register 29))⟩,
   ⟨none,.scalar (.product .wide false .w32 30 (.register 10) (.register 11))⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w64) 0 none (.register 28) (.register 30) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 108)⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 29 (.register 11))⟩,
   ⟨none,.scalar (.integerBinary .div false .w64 31 (.register 28) (.register 29))⟩,
   ⟨none,.scalar (.integerBinary .rem false .w64 32 (.register 28) (.register 29))⟩,
   ⟨none,.scalar (.shift true false .w64 31 (.register 31) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.shift true false .w64 32 (.register 32) (.immediate (.bits 32 3)))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 33 (.register 3))⟩,
   ⟨none,.scalar (.shift false false .w32 18 (.register 7) (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 34 (.register 18))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 34 (.register 31) (.register 34))⟩,
   ⟨none,.scalar (.product .low false .w64 34 (.register 34) (.register 33))⟩,
   ⟨none,.scalar (.integerBinary .bitAnd false .w32 18 (.register 7) (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.shift true false .w32 18 (.register 18) (.immediate (.bits 32 3)))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 35 (.register 18))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 34 (.register 34) (.register 35))⟩,
   ⟨none,.scalar (.shift true false .w64 34 (.register 34) (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 34 (.register 25) (.register 34))⟩,
   ⟨none,.scalar (.shift false false .w32 18 (.register 7) (.immediate (.bits 32 2)))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 35 (.register 18))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 35 (.register 32) (.register 35))⟩,
   ⟨none,.scalar (.product .low false .w64 35 (.register 35) (.register 33))⟩,
   ⟨none,.scalar (.integerBinary .bitAnd false .w32 18 (.register 7) (.immediate (.bits 32 3)))⟩,
   ⟨none,.scalar (.shift true false .w32 18 (.register 18) (.immediate (.bits 32 2)))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 36 (.register 18))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 35 (.register 35) (.register 36))⟩,
   ⟨none,.scalar (.shift true false .w64 35 (.register 35) (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 35 (.register 26) (.register 35))⟩,
   ⟨none,.scalar (.product .low false .w32 12 (.register 8) (.immediate (.bits 32 768)))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 19 (.immediate (.bits 32 0)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 12 (.register 12) (.register 19))⟩,
   ⟨none,.scalar (.shift true false .w32 13 (.register 7) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 13 (.register 12) (.register 13))⟩,
   ⟨none,.scalar (.shift true false .w32 14 (.register 7) (.immediate (.bits 32 3)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 14 (.register 14) (.immediate (.bits 32 512)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 14 (.register 12) (.register 14))⟩,
   ⟨none,.scalar (.integerBinary .bitAnd false .w32 15 (.register 7) (.immediate (.bits 32 7)))⟩,
   ⟨none,.scalar (.shift true false .w32 15 (.register 15) (.immediate (.bits 32 5)))⟩,
   ⟨none,.scalar (.integerBinary .bitAnd false .w32 16 (.register 7) (.immediate (.bits 32 8)))⟩,
   ⟨none,.scalar (.shift true false .w32 16 (.register 16) (.immediate (.bits 32 5)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 15 (.register 15) (.register 16))⟩,
   ⟨none,.scalar (.shift false false .w32 16 (.register 7) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.shift true false .w32 16 (.register 16) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 15 (.register 15) (.register 16))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 15 (.register 12) (.register 15))⟩,
   ⟨none,.scalar (.integerBinary .bitAnd false .w32 16 (.register 7) (.immediate (.bits 32 7)))⟩,
   ⟨none,.scalar (.shift true false .w32 16 (.register 16) (.immediate (.bits 32 5)))⟩,
   ⟨none,.scalar (.shift false false .w32 17 (.register 7) (.immediate (.bits 32 3)))⟩,
   ⟨none,.scalar (.shift true false .w32 17 (.register 17) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 16 (.register 16) (.register 17))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 16 (.register 16) (.immediate (.bits 32 512)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 16 (.register 12) (.register 16))⟩,
   ⟨none,.scalar (.move (.float .f32) 49 (.immediate (.real .f32 0)))⟩,
   ⟨none,.scalar (.move (.float .f32) 50 (.immediate (.real .f32 0)))⟩,
   ⟨none,.scalar (.move (.float .f32) 51 (.immediate (.real .f32 0)))⟩,
   ⟨none,.scalar (.move (.float .f32) 52 (.immediate (.real .f32 0)))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 20 (.immediate (.bits 32 0)))⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 20) (.register 3) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 90)⟩,
   ⟨none,.cpAsync ⟨.b16,.all,⟨.register 34,0⟩,⟨.register 13,0⟩,.full⟩⟩,
   ⟨none,.cpAsync ⟨.b8,.all,⟨.register 35,0⟩,⟨.register 14,0⟩,.full⟩⟩,
   ⟨none,.asyncCommit .copy⟩,
   ⟨none,.asyncWait ⟨.copy,0,.full⟩⟩,
   ⟨none,.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩⟩,
   ⟨none,.ldMatrix ⟨.four,false,.f16,.sharedCTA,⟨.register 15,0⟩,(fun i=>([43,44,45,46] : List Nat)[i.val]'(by exact i.isLt)),false⟩⟩,
   ⟨none,.ldMatrix ⟨.two,false,.f16,.sharedCTA,⟨.register 16,0⟩,(fun i=>([47,48] : List Nat)[i.val]'(by exact i.isLt)),false⟩⟩,
   ⟨none,.mma16816 ⟨.f16,(fun i=>([49,50,51,52] : List Nat)[i.val]'(by exact i.isLt)),(fun i=>.register (([43,44,45,46] : List Nat)[i.val]'(by exact i.isLt))),(fun i=>.register (([47,48] : List Nat)[i.val]'(by exact i.isLt))),(fun i=>.register (([49,50,51,52] : List Nat)[i.val]'(by exact i.isLt)))⟩⟩,
   ⟨none,.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 34 (.register 34) (.immediate (.bits 64 32)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 35 (.register 35) (.immediate (.bits 64 32)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 20 (.register 20) (.immediate (.bits 32 16)))⟩,
   ⟨none,.scalar (.branch 75)⟩,
   ⟨none,.scalar (.shift false false .w32 21 (.register 7) (.immediate (.bits 32 2)))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 37 (.register 21))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 37 (.register 31) (.register 37))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 38 (.register 2))⟩,
   ⟨none,.scalar (.product .low false .w64 37 (.register 37) (.register 38))⟩,
   ⟨none,.scalar (.integerBinary .bitAnd false .w32 21 (.register 7) (.immediate (.bits 32 3)))⟩,
   ⟨none,.scalar (.shift true false .w32 21 (.register 21) (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 39 (.register 21))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 39 (.register 32) (.register 39))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 37 (.register 37) (.register 39))⟩,
   ⟨none,.scalar (.shift true false .w64 37 (.register 37) (.immediate (.bits 32 2)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 37 (.register 27) (.register 37))⟩,
   ⟨none,.scalar (.shift true false .w64 38 (.register 38) (.immediate (.bits 32 5)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 38 (.register 37) (.register 38))⟩,
   ⟨none,.store ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 49,⟨.register 37,0⟩⟩⟩,
   ⟨none,.store ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 50,⟨.register 37,4⟩⟩⟩,
   ⟨none,.store ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 51,⟨.register 38,0⟩⟩⟩,
   ⟨none,.store ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 52,⟨.register 38,4⟩⟩⟩,
   ⟨none,.scalar .exit⟩]

def parameterByte (p : Params) (i : Fin 36) : SymbolicByte :=
  if ha : i.val<8 then integerBytes 8 p.a ⟨i.val,ha⟩
  else if hb : i.val<16 then integerBytes 8 p.b ⟨i.val-8,by omega⟩
  else if hc : i.val<24 then integerBytes 8 p.c ⟨i.val-16,by omega⟩
  else if hm : i.val<28 then integerBytes 4 p.m ⟨i.val-24,by omega⟩
  else if hn : i.val<32 then integerBytes 4 p.n ⟨i.val-28,by omega⟩
  else integerBytes 4 p.k ⟨i.val-32,by omega⟩

/-- Each CTA has its own dynamic shared allocation. Each warp owns 768
bytes: 512 for A, then 256 for B; these buffers are reused across K slices. -/
def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b32,.b64,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .global device=>
      if device=p.launch.device then
        if p.a.toNat≤address.offset.toNat ∧ address.offset.toNat<p.a.toNat+2*p.elements .a then
          some ⟨0,address.offset.toNat-p.a.toNat⟩
        else if p.b.toNat≤address.offset.toNat ∧ address.offset.toNat<p.b.toNat+2*p.elements .b then
          some ⟨1,address.offset.toNat-p.b.toNat⟩
        else if p.c.toNat≤address.offset.toNat ∧ address.offset.toNat<p.c.toNat+4*p.elements .c then
          some ⟨2,address.offset.toNat-p.c.toNat⟩
        else none
      else none
    | .kernelParam device grid=>
      if device=p.launch.device ∧ grid=p.launch.grid ∧ address.offset.toNat<40 then
        some ⟨3,address.offset.toNat⟩ else none
    | .shared owner=>
      if owner.cluster.device=p.launch.device ∧ owner.cluster.grid=p.launch.grid ∧
          owner.cluster.cluster=owner.block ∧ owner.block<p.grid.toNat ∧ address.offset.toNat<768*p.warps then
        some ⟨4+owner.block,address.offset.toNat⟩ else none
    | _=>none,EntryParameters.imageOfBytes p.launch 36 (parameterByte p)⟩

/-- Matrix bytes preserve the paper's symbolic real-fragment abstraction.
The boolean selects physical row-major or column-major storage. -/
noncomputable def matrixByte (format : FloatFormat) (columnMajor : Bool)
    (rows cols : Nat) (matrix : Matrix rows cols)
    (offset : Fin (format.bytes*(rows*cols))) : SymbolicByte :=
  let cell:=offset.val/format.bytes
  have positive:=format.bytes_positive
  have cellLt : cell<rows*cols := by
    dsimp only [cell]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    simpa only [Nat.mul_comm] using offset.isLt
  have rowsPos : 0<rows := by
    by_contra h
    have hz : rows=0 := by omega
    simp [hz] at cellLt
  have colsPos : 0<cols := by
    by_contra h
    have hz : cols=0 := by omega
    simp [hz] at cellLt
  let row : Fin rows:=if columnMajor then
      ⟨cell%rows,Nat.mod_lt _ rowsPos⟩
    else ⟨cell/cols,(Nat.div_lt_iff_lt_mul colsPos).mpr cellLt⟩
  let col : Fin cols:=if columnMajor then
      ⟨cell/rows,by
        apply (Nat.div_lt_iff_lt_mul rowsPos).mpr
        simpa only [Nat.mul_comm] using cellLt⟩
    else ⟨cell%cols,Nat.mod_lt _ colsPos⟩
  realBytes format (matrix row col) ⟨offset.val%format.bytes,Nat.mod_lt _ positive⟩

structure Pre (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) : Prop where
  geometry : (geometry p).structuralValidity
  fullWarps : 0<p.warps ∧ p.warps≤32
  rowsDivisible : 16∣p.m.toNat
  colsDivisible : 8∣p.n.toNat
  innerDivisible : 16∣p.k.toNat
  tileCoverage : tileCount p≤p.grid.toNat*p.warps
  aligned : ∀ buffer,0<p.elements buffer →
    (p.pointer buffer).toNat%(if buffer=.c then 4 else 16)=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+buffer.bytes*p.elements buffer≤2^64
  disjoint : ∀ first second,first≠second →
    p.elements first=0 ∨ p.elements second=0 ∨
    (p.pointer first).toNat+first.bytes*p.elements first≤(p.pointer second).toNat ∨
    (p.pointer second).toNat+second.bytes*p.elements second≤(p.pointer first).toNat
  parameterBytes : ∀ i : Fin 36,initial ⟨3,i.val⟩=parameterByte p i
  inputA : ∀ i : Fin (2*(p.m.toNat*p.k.toNat)),
    initial ⟨0,i.val⟩=matrixByte .f16 false p.m.toNat p.k.toNat a i
  inputB : ∀ i : Fin (2*(p.k.toNat*p.n.toNat)),
    initial ⟨1,i.val⟩=matrixByte .f16 true p.k.toNat p.n.toNat b i

noncomputable def product (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) : Matrix p.m.toNat p.n.toNat :=
  fun row col=>∑ j : Fin p.k.toNat,a row j*b j col

noncomputable def Post (p : Params) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (final : InitialMemory) : Prop :=
  ∀ i : Fin (4*(p.m.toNat*p.n.toNat)),
    final ⟨2,i.val⟩=matrixByte .f32 false p.m.toNat p.n.toNat (product p a b) i

noncomputable def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry p,profile,memory p,initial⟩

noncomputable def initialFor (p : Params)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=0 then
    if h : byte.offset<2*(p.m.toNat*p.k.toNat) then
      matrixByte .f16 false p.m.toNat p.k.toNat a ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=1 then
    if h : byte.offset<2*(p.k.toNat*p.n.toNat) then
      matrixByte .f16 true p.k.toNat p.n.toNat b ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=3 then
    if h : byte.offset<36 then parameterByte p ⟨byte.offset,h⟩ else other byte
  else other byte

def demoParams : Params := ⟨⟨0,0⟩,3,2,32,16,32,4096,8192,12288⟩
def zeroInnerParams : Params := {demoParams with k:=0}

abbrev ParameterSlot := Fin 6

def slotOffset (slot : ParameterSlot) : Nat :=
  match slot.val with | 0=>0 | 1=>8 | 2=>16 | 3=>24 | 4=>28 | _=>32

def slotSize (slot : ParameterSlot) : Nat := if slot.val<3 then 8 else 4

def slotType (slot : ParameterSlot) : ScalarType :=
  if slot.val<3 then .unsigned .w64 else .unsigned .w32

def slotDst (slot : ParameterSlot) : Nat :=
  match slot.val with | 0=>25 | 1=>26 | 2=>27 | 3=>1 | 4=>2 | _=>3

def parameterLoad (slot : ParameterSlot) : ScalarLoad :=
  ⟨slotType slot,.param,⟨.weak,none,.generic⟩,slotDst slot,
    ⟨.immediate (.bits 64 (BitVec.ofNat 64 (slotOffset slot))),0⟩⟩

def parameterAccess (p : Params) (slot : ParameterSlot) (encoded : EncodedScalar)
    (hsize : encoded.size=slotSize slot) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (slotOffset slot),
      encoded.size,encoded.positive,by
        rw [hsize];fin_cases slot <;> decide⟩,encoded.bytes⟩

def parameterResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (hsize : encoded.size=slotSize slot) : MachineState :=
  ((s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
        some (parameterAccess p slot encoded hsize),none⟩).advance).write
    (slotDst slot) value

noncomputable abbrev runState (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (steps : Nat) :=
  MachineState.run program (geometry p) thread profile (memory p) O steps

def parameterEvent (p : Params) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot)
    (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,slot.val+1,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (parameterAccess p slot encoded hsize),none⟩⟩

structure ParameterArgument (slot : ParameterSlot) where
  value : Scalar
  encoded : EncodedScalar
  size : encoded.size=slotSize slot
  typed : (slotType slot).accepts value
  encoding : encodeMemoryValue (slotType slot) value=some encoded

/-- The six host-passed scalar arguments, with their actual ABI encodings. -/
def parameterArguments (p : Params) : ∀ slot : ParameterSlot,ParameterArgument slot :=
  Fin.cases ⟨.bits 64 p.a,encodeInteger .w64 p.a,rfl,rfl,rfl⟩
    (Fin.cases ⟨.bits 64 p.b,encodeInteger .w64 p.b,rfl,rfl,rfl⟩
      (Fin.cases ⟨.bits 64 p.c,encodeInteger .w64 p.c,rfl,rfl,rfl⟩
        (Fin.cases ⟨.bits 32 p.m,encodeInteger .w32 p.m,rfl,rfl,rfl⟩
          (Fin.cases ⟨.bits 32 p.n,encodeInteger .w32 p.n,rfl,rfl,rfl⟩
            (Fin.cases ⟨.bits 32 p.k,encodeInteger .w32 p.k,rfl,rfl,rfl⟩
              (fun i=>Fin.elim0 i))))))

def parameterPrefix (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) : Nat → MachineState
  | 0=>MachineState.initial (geometry p) thread
  | n+1=>
    let previous:=parameterPrefix p thread answers n
    if h : n<6 then
      let slot : ParameterSlot:=⟨n,h⟩
      let answer:=answers slot
      parameterResult p thread previous slot answer.value answer.encoded answer.size
    else previous


end AmpereTiledMatmul
