import Common.Proof
import Frontend.Parameters
import Kernels.FlashAttention.Ptx
namespace FlashAttention
open PTX.Model
abbrev Word := BitVec 32
abbrev Matrix (rows cols : Nat) := Fin rows → Fin cols → ℝ

structure Params where
  launch : LaunchId
  gridCols : Nat
  gridRows : Nat
  blockCols : Nat
  blockRows : Nat
  m : Word
  n : Word
  d : Word
  q : BitVec 64
  k : BitVec 64
  v : BitVec 64
  o : BitVec 64
  deriving Repr

inductive Buffer where
  | q | k | v | o
  deriving DecidableEq, Repr

def Params.pointer (p : Params) : Buffer → BitVec 64
  | .q=>p.q | .k=>p.k | .v=>p.v | .o=>p.o
def Params.elements (p : Params) : Buffer → Nat
  | .q | .o=>p.m.toNat*p.d.toNat
  | .k | .v=>p.n.toNat*p.d.toNat

def geometry (p : Params) : LaunchGeometry :=
  ⟨p.launch,⟨p.gridCols,p.gridRows,1⟩,⟨p.blockCols,p.blockRows,1⟩,⟨1,1,1⟩⟩
def row (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  thread.block.y.val*p.blockRows+thread.localThread.y.val
def col (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  thread.block.x.val*p.blockCols+thread.localThread.x.val

noncomputable def matrixByte (rows cols : Nat) (matrix : Matrix rows cols)
    (offset : Fin (4*(rows*cols))) : SymbolicByte :=
  let cell:=offset.val/4
  have cellLt : cell<rows*cols := by dsimp [cell];omega
  have colsPos : 0<cols := by
    by_contra h
    have hz : cols=0 := by omega
    simp [hz] at cellLt
  let r : Fin rows:=⟨cell/cols,(Nat.div_lt_iff_lt_mul colsPos).mpr cellLt⟩
  let c : Fin cols:=⟨cell%cols,Nat.mod_lt _ colsPos⟩
  realBytes .f32 (matrix r c) ⟨offset.val%4,by change offset.val%4<4;omega⟩

def parameterSymbols : List Source.AddressSymbol :=
  [⟨"Q",64,0⟩,⟨"K",64,8⟩,⟨"V",64,16⟩,⟨"O",64,24⟩,
   ⟨"M",64,32⟩,⟨"N",64,36⟩,⟨"D",64,40⟩,⟨"Scale",64,44⟩]

/-- Explicit real-abstraction ABI convention: PTX ex2 computes exp(log2*x),
so the launch scale is desired_alpha/log2. No rational log2e literal is
silently treated as its ideal irrational value. -/
noncomputable def parameterByte (p : Params) (alpha : ℝ) (i : Fin 48) : SymbolicByte :=
  if hq : i.val<8 then integerBytes 8 p.q ⟨i.val,hq⟩
  else if hk : i.val<16 then integerBytes 8 p.k ⟨i.val-8,by omega⟩
  else if hv : i.val<24 then integerBytes 8 p.v ⟨i.val-16,by omega⟩
  else if ho : i.val<32 then integerBytes 8 p.o ⟨i.val-24,by omega⟩
  else if hm : i.val<36 then integerBytes 4 p.m ⟨i.val-32,by omega⟩
  else if hn : i.val<40 then integerBytes 4 p.n ⟨i.val-36,by omega⟩
  else if hd : i.val<44 then integerBytes 4 p.d ⟨i.val-40,by omega⟩
  else realBytes .f32 (alpha/Real.log 2) ⟨i.val-44,by change i.val-44<4;omega⟩

def memory {initial : InitialMemory} (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .global device=>
      if device=p.launch.device then
        if p.q.toNat≤address.offset.toNat ∧ address.offset.toNat<p.q.toNat+4*p.elements .q then
          some ⟨0,address.offset.toNat-p.q.toNat⟩
        else if p.k.toNat≤address.offset.toNat ∧ address.offset.toNat<p.k.toNat+4*p.elements .k then
          some ⟨1,address.offset.toNat-p.k.toNat⟩
        else if p.v.toNat≤address.offset.toNat ∧ address.offset.toNat<p.v.toNat+4*p.elements .v then
          some ⟨2,address.offset.toNat-p.v.toNat⟩
        else if p.o.toNat≤address.offset.toNat ∧ address.offset.toNat<p.o.toNat+4*p.elements .o then
          some ⟨3,address.offset.toNat-p.o.toNat⟩
        else none
      else none
    | .kernelParam device grid=>
      if device=p.launch.device ∧ grid=p.launch.grid ∧ address.offset.toNat<48 then
        some ⟨4,address.offset.toNat⟩ else none
    | _=>none,EntryParameters.imageOfBytes p.launch 48 (fun i=>initial ⟨4,i.val⟩)⟩

structure Pre (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat)
    (alpha : ℝ) : Prop where
  geometry : (geometry p).structuralValidity
  rowCoverage : p.m.toNat≤p.gridRows*p.blockRows
  colCoverage : p.d.toNat≤p.gridCols*p.blockCols
  rowNoWrap : p.gridRows*p.blockRows≤2^32
  colNoWrap : p.gridCols*p.blockCols≤2^32
  nonemptyKeys : 0<p.m.toNat*p.d.toNat → 0<p.n.toNat
  aligned : ∀ buffer,0<p.elements buffer → (p.pointer buffer).toNat%4=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.elements buffer≤2^64
  disjoint : ∀ first second,first≠second →
    p.elements first=0 ∨ p.elements second=0 ∨
    (p.pointer first).toNat+4*p.elements first≤(p.pointer second).toNat ∨
    (p.pointer second).toNat+4*p.elements second≤(p.pointer first).toNat
  parameterBytes : ∀ i : Fin 48,initial ⟨4,i.val⟩=parameterByte p alpha i
  inputQ : ∀ i : Fin (4*(p.m.toNat*p.d.toNat)),initial ⟨0,i.val⟩=matrixByte _ _ q i
  inputK : ∀ i : Fin (4*(p.n.toNat*p.d.toNat)),initial ⟨1,i.val⟩=matrixByte _ _ k i
  inputV : ∀ i : Fin (4*(p.n.toNat*p.d.toNat)),initial ⟨2,i.val⟩=matrixByte _ _ v i

noncomputable def dot (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k : Matrix p.n.toNat p.d.toNat) (r : Fin p.m.toNat) (j : Fin p.n.toNat) : ℝ :=
  ∑ d : Fin p.d.toNat,q r d*k j d

noncomputable def attention (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) : Matrix p.m.toNat p.d.toNat :=
  fun r c=>(∑ j : Fin p.n.toNat,Real.exp (alpha*dot p q k r j)*v j c)/
    (∑ j : Fin p.n.toNat,Real.exp (alpha*dot p q k r j))

noncomputable def Post (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (final : InitialMemory) : Prop :=
  ∀ i : Fin (4*(p.m.toNat*p.d.toNat)),final ⟨3,i.val⟩=matrixByte _ _ (attention p q k v alpha) i

noncomputable def initialFor (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=0 then
    if h : byte.offset<4*(p.m.toNat*p.d.toNat) then matrixByte _ _ q ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=1 then
    if h : byte.offset<4*(p.n.toNat*p.d.toNat) then matrixByte _ _ k ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=2 then
    if h : byte.offset<4*(p.n.toNat*p.d.toNat) then matrixByte _ _ v ⟨byte.offset,h⟩ else other byte
  else if byte.allocation=4 then
    if h : byte.offset<48 then parameterByte p alpha ⟨byte.offset,h⟩ else other byte
  else other byte

def demoParams : Params := ⟨⟨0,0⟩,1,1,3,2,2,3,2,4096,8192,12288,16384⟩
def emptyOutputParams : Params := {demoParams with m:=0,n:=0}

/-- The complete independent PTX reconstruction. Source correspondence is
checked by Lean; the generator is not trusted for semantics. -/
def program : List Instruction :=
  [⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,11,⟨.immediate (.bits 64 0),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,12,⟨.immediate (.bits 64 8),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,13,⟨.immediate (.bits 64 16),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,14,⟨.immediate (.bits 64 24),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w32,.param,⟨.weak,none,.generic⟩,1,⟨.immediate (.bits 64 32),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w32,.param,⟨.weak,none,.generic⟩,2,⟨.immediate (.bits 64 36),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w32,.param,⟨.weak,none,.generic⟩,3,⟨.immediate (.bits 64 40),0⟩⟩⟩,
   ⟨none,.load ⟨.float .f32,.param,⟨.weak,none,.generic⟩,23,⟨.immediate (.bits 64 44),0⟩⟩⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 4 (.special .ctaidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 5 (.special .ntidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 6 (.special .tidX))⟩,
   ⟨none,.scalar (.integerMad .low false .w32 7 (.register 4) (.register 5) (.register 6))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 4 (.special .ctaidY))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 5 (.special .ntidY))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 6 (.special .tidY))⟩,
   ⟨none,.scalar (.integerMad .low false .w32 8 (.register 4) (.register 5) (.register 6))⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 8) (.register 1) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 73)⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 3) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 73)⟩,
   ⟨none,.scalar (.compare .eq (.unsigned .w32) 0 none (.register 2) (.immediate (.bits 32 0)) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 73)⟩,
   ⟨none,.scalar (.product .wide false .w32 15 (.register 8) (.register 3))⟩,
   ⟨none,.scalar (.product .low false .w64 15 (.register 15) (.immediate (.bits 64 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 15 (.register 11) (.register 15))⟩,
   ⟨none,.scalar (.move (.unsigned .w64) 16 (.register 12))⟩,
   ⟨none,.scalar (.product .wide false .w32 22 (.register 7) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 17 (.register 13) (.register 22))⟩,
   ⟨none,.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 18 (.register 3))⟩,
   ⟨none,.scalar (.product .low false .w64 18 (.register 18) (.immediate (.bits 64 4)))⟩,
   ⟨none,.scalar (.product .wide false .w32 21 (.register 8) (.register 3))⟩,
   ⟨none,.scalar (.product .low false .w64 21 (.register 21) (.immediate (.bits 64 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 21 (.register 21) (.register 22))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 21 (.register 14) (.register 21))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 9 (.immediate (.bits 32 0)))⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 9) (.register 2) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 71)⟩,
   ⟨none,.scalar (.move (.float .f32) 27 (.immediate (.real .f32 0)))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 10 (.immediate (.bits 32 0)))⟩,
   ⟨none,.scalar (.move (.unsigned .w64) 19 (.register 15))⟩,
   ⟨none,.scalar (.move (.unsigned .w64) 20 (.register 16))⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 10) (.register 3) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 50)⟩,
   ⟨none,.load ⟨.float .f32,.global,⟨.weak,none,.generic⟩,28,⟨.register 19,0⟩⟩⟩,
   ⟨none,.load ⟨.float .f32,.global,⟨.weak,none,.generic⟩,29,⟨.register 20,0⟩⟩⟩,
   ⟨none,.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 27 (.register 28) (.register 29) (.register 27))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 19 (.register 19) (.immediate (.bits 64 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 20 (.register 20) (.immediate (.bits 64 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 10 (.register 10) (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.branch 41)⟩,
   ⟨none,.scalar (.realBinary .mul .f32 ⟨none,.precise,false,false⟩ 30 (.register 27) (.register 23))⟩,
   ⟨none,.load ⟨.float .f32,.global,⟨.weak,none,.generic⟩,31,⟨.register 17,0⟩⟩⟩,
   ⟨none,.scalar (.compare .eq (.unsigned .w32) 0 none (.register 9) (.immediate (.bits 32 0)) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 64)⟩,
   ⟨none,.scalar (.realBinary .max .f32 ⟨none,.precise,false,false⟩ 32 (.register 24) (.register 30))⟩,
   ⟨none,.scalar (.realBinary .sub .f32 ⟨none,.precise,false,false⟩ 33 (.register 24) (.register 32))⟩,
   ⟨none,.scalar (.realUnary .exp2 .f32 ⟨none,.approx,false,false⟩ 33 (.register 33))⟩,
   ⟨none,.scalar (.realBinary .sub .f32 ⟨none,.precise,false,false⟩ 34 (.register 30) (.register 32))⟩,
   ⟨none,.scalar (.realUnary .exp2 .f32 ⟨none,.approx,false,false⟩ 34 (.register 34))⟩,
   ⟨none,.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 25 (.register 33) (.register 25) (.register 34))⟩,
   ⟨none,.scalar (.realBinary .mul .f32 ⟨none,.precise,false,false⟩ 35 (.register 34) (.register 31))⟩,
   ⟨none,.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 26 (.register 33) (.register 26) (.register 35))⟩,
   ⟨none,.scalar (.move (.float .f32) 24 (.register 32))⟩,
   ⟨none,.scalar (.branch 67)⟩,
   ⟨none,.scalar (.move (.float .f32) 24 (.register 30))⟩,
   ⟨none,.scalar (.move (.float .f32) 25 (.immediate (.real .f32 1)))⟩,
   ⟨none,.scalar (.move (.float .f32) 26 (.register 31))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 16 (.register 16) (.register 18))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 17 (.register 17) (.register 18))⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 9 (.register 9) (.immediate (.bits 32 1)))⟩,
   ⟨none,.scalar (.branch 35)⟩,
   ⟨none,.scalar (.realBinary .div .f32 ⟨some .rn,.precise,false,false⟩ 26 (.register 26) (.register 25))⟩,
   ⟨none,.store ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 26,⟨.register 21,0⟩⟩⟩,
   ⟨none,.scalar .exit⟩]


def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry p,profile,memory (initial:=initial) p,initial⟩
abbrev ParameterSlot := Fin 8

def slotOffset (slot : ParameterSlot) : Nat :=
  match slot.val with | 0=>0 | 1=>8 | 2=>16 | 3=>24 | 4=>32 | 5=>36 | 6=>40 | _=>44
def slotSize (slot : ParameterSlot) : Nat := if slot.val<4 then 8 else 4
def slotType (slot : ParameterSlot) : ScalarType :=
  if slot.val<4 then .unsigned .w64 else if slot.val<7 then .unsigned .w32 else .float .f32
def slotDst (slot : ParameterSlot) : Nat :=
  match slot.val with | 0=>11 | 1=>12 | 2=>13 | 3=>14 | 4=>1 | 5=>2 | 6=>3 | _=>23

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

noncomputable abbrev runState {initial : InitialMemory} (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (steps : Nat) :=
  MachineState.run program (geometry p) thread profile (memory (initial:=initial) p) O steps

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

def parameterPrefix (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) : Nat → MachineState
  | 0=>MachineState.initial (geometry p) thread
  | n+1=>
    let previous:=parameterPrefix p thread answers n
    if h : n<8 then
      let slot : ParameterSlot:=⟨n,h⟩
      let answer:=answers slot
      parameterResult p thread previous slot answer.value answer.encoded answer.size
    else previous


end FlashAttention
