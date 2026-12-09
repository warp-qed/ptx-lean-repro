import Common.Proof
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
    | _ => none,
    EntryParameters.imageOfBytes p.launch 36 (parameterByte p)⟩

structure Pre (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) : Prop where
  geometry : (geometry p).structuralValidity
  rowCoverage : p.m.toNat≤p.gridRows*p.blockRows
  colCoverage : p.n.toNat≤p.gridCols*p.blockCols
  rowNoWrap : p.gridRows*p.blockRows≤2^32
  colNoWrap : p.gridCols*p.blockCols≤2^32
  aligned : ∀ buffer,0<p.elements buffer → (p.pointer buffer).toNat%4=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.elements buffer≤2^64
  disjoint : ∀ first second,first≠second →
    p.elements first=0 ∨ p.elements second=0 ∨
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



abbrev ParameterSlot := Fin 6

def slotOffset (slot : ParameterSlot) : Nat :=
  match slot.val with | 0=>0 | 1=>8 | 2=>16 | 3=>24 | 4=>28 | _=>32

def slotSize (slot : ParameterSlot) : Nat := if slot.val<3 then 8 else 4

def slotType (slot : ParameterSlot) : ScalarType :=
  if slot.val<3 then .unsigned .w64 else .unsigned .w32

def slotDst (slot : ParameterSlot) : Nat :=
  match slot.val with | 0=>10 | 1=>11 | 2=>12 | 3=>1 | 4=>2 | _=>3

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

def colWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.block.x.val*BitVec.ofNat 32 p.blockCols+
    BitVec.ofNat 32 thread.localThread.x.val

def rowWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.block.y.val*BitVec.ofNat 32 p.blockRows+
    BitVec.ofNat 32 thread.localThread.y.val

def coordinateDst (i : Fin 8) : Register :=
  match i.val with | 0=>4 | 1=>5 | 2=>6 | 3=>7 | 4=>4 | 5=>5 | 6=>6 | _=>8

def coordinateValue (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 8) : Scalar :=
  match i.val with
  | 0 => .bits 32 (BitVec.ofNat 32 thread.block.x.val)
  | 1 => .bits 32 (BitVec.ofNat 32 p.blockCols)
  | 2 => .bits 32 (BitVec.ofNat 32 thread.localThread.x.val)
  | 3 => .bits 32 (colWord p thread)
  | 4 => .bits 32 (BitVec.ofNat 32 thread.block.y.val)
  | 5 => .bits 32 (BitVec.ofNat 32 p.blockRows)
  | 6 => .bits 32 (BitVec.ofNat 32 thread.localThread.y.val)
  | _ => .bits 32 (rowWord p thread)

def coordinateOpcode (i : Fin 8) : ScalarOpcode :=
  match i.val with
  | 0 => .move (.unsigned .w32) 4 (.special .ctaidX)
  | 1 => .move (.unsigned .w32) 5 (.special .ntidX)
  | 2 => .move (.unsigned .w32) 6 (.special .tidX)
  | 3 => .integerMad .low false .w32 7 (.register 4) (.register 5) (.register 6)
  | 4 => .move (.unsigned .w32) 4 (.special .ctaidY)
  | 5 => .move (.unsigned .w32) 5 (.special .ntidY)
  | 6 => .move (.unsigned .w32) 6 (.special .tidY)
  | _ => .integerMad .low false .w32 8 (.register 4) (.register 5) (.register 6)


def coordinatePrefix (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    Nat → MachineState
  | 0 => s
  | n+1 =>
    let previous := coordinatePrefix p thread s n
    if h : n<8 then previous.advance.write (coordinateDst ⟨n,h⟩) (coordinateValue p thread ⟨n,h⟩)
    else previous

def rowInactive (p : Params) (thread : ThreadCoord (geometry p)) (m : BitVec 32) : Bool :=
  integerCompare .ge false (rowWord p thread) m

def afterRowCompare (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m : BitVec 32) : MachineState :=
  (coordinatePrefix p thread s 8).advance.write 0 (.predicate (rowInactive p thread m))

def afterRowGuard (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m : BitVec 32) : MachineState :=
  if rowInactive p thread m then {(afterRowCompare p thread s m).advance with pc:=41}
  else (afterRowCompare p thread s m).advance

def exitResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  {s.advance with
    status:=.exited
    events:=s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.threadExit⟩]}

def colInactive (p : Params) (thread : ThreadCoord (geometry p)) (n : BitVec 32) : Bool :=
  integerCompare .ge false (colWord p thread) n

def afterColCompare (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m n : BitVec 32) : MachineState :=
  (afterRowGuard p thread s m).advance.write 0 (.predicate (colInactive p thread n))

def afterColGuard (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m n : BitVec 32) : MachineState :=
  if colInactive p thread n then {(afterColCompare p thread s m n).advance with pc:=41}
  else (afterColCompare p thread s m n).advance

def rowProduct (p : Params) (thread : ThreadCoord (geometry p)) (k : BitVec 32) : BitVec 64 :=
  integerWideProduct false (rowWord p thread) k

def colBytes (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  integerWideProduct false (colWord p thread) (4 : BitVec 32)

def strideBytes (n : BitVec 32) : BitVec 64 := n.setWidth 64 * 4

def initialDst (i : Fin 9) : Register :=
  match i.val with | 0=>18 | 1=>9 | 2=>13 | 3=>13 | 4=>14 | 5=>13 | 6=>15 | _=>16

def initialValue (p : Params) (thread : ThreadCoord (geometry p))
    (n k : BitVec 32) (aPtr bPtr : BitVec 64) (i : Fin 9) : Scalar :=
  match i.val with
  | 0 => .real .f32 0
  | 1 => .bits 32 0
  | 2 => .bits 64 (rowProduct p thread k)
  | 3 => .bits 64 (rowProduct p thread k*4)
  | 4 => .bits 64 (aPtr+rowProduct p thread k*4)
  | 5 => .bits 64 (colBytes p thread)
  | 6 => .bits 64 (bPtr+colBytes p thread)
  | 7 => .bits 64 (n.setWidth 64)
  | _ => .bits 64 (strideBytes n)

def initialOpcode (i : Fin 9) : ScalarOpcode :=
  match i.val with
  | 0 => .move (.float .f32) 18 (.immediate (.real .f32 0))
  | 1 => .move (.unsigned .w32) 9 (.immediate (.bits 32 0))
  | 2 => .product .wide false .w32 13 (.register 8) (.register 3)
  | 3 => .product .low false .w64 13 (.register 13) (.immediate (.bits 64 4))
  | 4 => .integerBinary .add false .w64 14 (.register 10) (.register 13)
  | 5 => .product .wide false .w32 13 (.register 7) (.immediate (.bits 32 4))
  | 6 => .integerBinary .add false .w64 15 (.register 11) (.register 13)
  | 7 => .integerConvert ⟨false,.w32,false,.w64⟩ 16 (.register 2)
  | _ => .product .low false .w64 16 (.register 16) (.immediate (.bits 64 4))

def initialPrefix (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (m n k : BitVec 32) (aPtr bPtr : BitVec 64) : Nat → MachineState
  | 0 => afterColGuard p thread s m n
  | count+1 =>
    let previous := initialPrefix p thread s m n k aPtr bPtr count
    if h : count<9 then previous.advance.write (initialDst ⟨count,h⟩)
      (initialValue p thread n k aPtr bPtr ⟨count,h⟩)
    else previous

def loopInactive (k : BitVec 32) (j : Nat) : Bool :=
  integerCompare .ge false (BitVec.ofNat 32 j) k

def loopCompared (s : MachineState) (k : BitVec 32) (j : Nat) : MachineState :=
  s.advance.write 0 (.predicate (loopInactive k j))

def loopGuarded (s : MachineState) (k : BitVec 32) (j : Nat) : MachineState :=
  if loopInactive k j then {(loopCompared s k j).advance with pc:=36}
  else (loopCompared s k j).advance



inductive MatrixInput where
  | a | b
  deriving DecidableEq, Repr

def inputLoad (input : MatrixInput) : ScalarLoad :=
  match input with
  | .a => ⟨.float .f32,.global,⟨.weak,none,.generic⟩,19,⟨.register 14,0⟩⟩
  | .b => ⟨.float .f32,.global,⟨.weak,none,.generic⟩,20,⟨.register 15,0⟩⟩

def inputPC : MatrixInput → Nat
  | .a => 29 | .b => 30

def inputReadResult (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (input : MatrixInput) (value : ℝ) (access : MemoryAccess SymbolicByte) :
    MachineState :=
  ({(s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
      with query:=s.query+1}).write (inputLoad input).dst (.real .f32 value)



def tailDst (i : Fin 4) : Register :=
  match i.val with | 0=>18 | 1=>14 | 2=>15 | _=>9

def tailValue (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j : Nat) (i : Fin 4) : Scalar :=
  match i.val with
  | 0=>.real .f32 (a*b+acc)
  | 1=>.bits 64 (aPtr+4)
  | 2=>.bits 64 (bPtr+stride)
  | _=>.bits 32 (BitVec.ofNat 32 (j+1))

def tailOpcode (i : Fin 5) : ScalarOpcode :=
  match i.val with
  | 0=>.realFma .f32 ⟨some .rn,.precise,false,false⟩ 18
      (.register 19) (.register 20) (.register 18)
  | 1=>.integerBinary .add false .w64 14 (.register 14) (.immediate (.bits 64 4))
  | 2=>.integerBinary .add false .w64 15 (.register 15) (.register 16)
  | 3=>.integerBinary .add false .w32 9 (.register 9) (.immediate (.bits 32 1))
  | _=>.branch 27

def tailPrefix (s : MachineState) (a b acc : ℝ) (aPtr bPtr stride : BitVec 64) (j : Nat) :
    Nat → MachineState
  | 0=>s
  | count+1=>
    let previous := tailPrefix s a b acc aPtr bPtr stride j count
    if h : count<4 then previous.advance.write (tailDst ⟨count,h⟩)
      (tailValue a b acc aPtr bPtr stride j ⟨count,h⟩)
    else if count=4 then {previous.advance with pc:=27}
    else previous

def inputPointerRegister : MatrixInput → Register
  | .a=>14 | .b=>15

structure IterationData where
  a : ℝ
  b : ℝ
  readA : MemoryAccess SymbolicByte
  readB : MemoryAccess SymbolicByte

structure LoopInvariant (s : MachineState) (k : BitVec 32) (j : Nat)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) : Prop where
  pc : s.pc=27
  running : s.status=.running
  counter : s.registers 9=some (.bits 32 (BitVec.ofNat 32 j))
  inner : s.registers 3=some (.bits 32 k)
  accumulator : s.registers 18=some (.real .f32 acc)
  aPointer : s.registers 14=some (.bits 64 aPtr)
  bPointer : s.registers 15=some (.bits 64 bPtr)
  stride : s.registers 16=some (.bits 64 stride)

def iterationResult (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (k : BitVec 32) (j : Nat) (data : IterationData)
    (acc : ℝ) (aPtr bPtr stride : BitVec 64) : MachineState :=
  tailPrefix (inputReadResult p thread
    (inputReadResult p thread (loopGuarded s k j) .a data.a data.readA) .b data.b data.readB)
    data.a data.b acc aPtr bPtr stride j 5

def pointerAfter (pointer increment : BitVec 64) : Nat → BitVec 64
  | 0=>pointer
  | n+1=>pointerAfter pointer increment n+increment

/-- History is newest first. These are state normal forms, admitted only when
the following actual-query/access facts and the common-run equality are proved. -/

def historyAccumulator : List IterationData → ℝ
  | []=>0
  | data::earlier=>data.a*data.b+historyAccumulator earlier

def historyState (p : Params) (thread : ThreadCoord (geometry p))
    (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64) :
    List IterationData → MachineState
  | []=>entry
  | data::earlier=>
      iterationResult p thread (historyState p thread entry k a0 b0 stride earlier)
        k earlier.length data (historyAccumulator earlier)
        (pointerAfter a0 4 earlier.length) (pointerAfter b0 stride earlier.length) stride

def HistoryValid (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (entry : MachineState) (k : BitVec 32) (a0 b0 stride : BitVec 64) :
    List IterationData → Prop
  | []=>True
  | data::earlier=>
      HistoryValid p thread O entry k a0 b0 stride earlier ∧ earlier.length<k.toNat ∧
      O (historyState p thread entry k a0 b0 stride earlier).query=.scalar (.real .f32 data.a) ∧
      O ((historyState p thread entry k a0 b0 stride earlier).query+1)=.scalar (.real .f32 data.b) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (pointerAfter a0 4 earlier.length) ⟨4,by decide,realBytes .f32 data.a⟩ 4=.ok data.readA ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (pointerAfter b0 stride earlier.length) ⟨4,by decide,realBytes .f32 data.b⟩ 4=.ok data.readB

def inputEvent (p : Params) (thread : ThreadCoord (geometry p))
    (instruction : Nat) (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩⟩

def historyEvents (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat) :
    List IterationData → List (Event SymbolicByte)
  | []=>[]
  | data::earlier=>historyEvents p thread instruction earlier++
      [inputEvent p thread (instruction+9*earlier.length+2) data.readA,
       inputEvent p thread (instruction+9*earlier.length+3) data.readB]

def outputAddress (row : BitVec 32) (stride colOffset cPtr : BitVec 64) : BitVec 64 :=
  cPtr+(row.setWidth 64*stride+colOffset)

def outputValue (row : BitVec 32) (stride colOffset cPtr : BitVec 64) (i : Fin 4) : BitVec 64 :=
  match i.val with
  | 0=>row.setWidth 64
  | 1=>row.setWidth 64*stride
  | 2=>row.setWidth 64*stride+colOffset
  | _=>outputAddress row stride colOffset cPtr

def outputOpcode (i : Fin 4) : ScalarOpcode :=
  match i.val with
  | 0=>.integerConvert ⟨false,.w32,false,.w64⟩ 17 (.register 8)
  | 1=>.product .low false .w64 17 (.register 17) (.register 16)
  | 2=>.integerBinary .add false .w64 17 (.register 17) (.register 13)
  | _=>.integerBinary .add false .w64 17 (.register 12) (.register 17)

def outputPrefix (s : MachineState) (row : BitVec 32) (stride colOffset cPtr : BitVec 64) :
    Nat → MachineState
  | 0=>s
  | count+1=>
    let previous:=outputPrefix s row stride colOffset cPtr count
    if h : count<4 then previous.advance.write 17 (.bits 64 (outputValue row stride colOffset cPtr ⟨count,h⟩))
    else previous

def outputStore : ScalarStore :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 18,⟨.register 17,0⟩⟩

def outputResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (access : MemoryAccess SymbolicByte) : MachineState :=
  (s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance

structure RawParameters where
  answers : ∀ slot,ParameterArgument slot
  aPtr : BitVec 64
  bPtr : BitVec 64
  cPtr : BitVec 64
  m : BitVec 32
  n : BitVec 32
  k : BitVec 32
  aValue : (answers 0).value=.bits 64 aPtr
  bValue : (answers 1).value=.bits 64 bPtr
  cValue : (answers 2).value=.bits 64 cPtr
  mValue : (answers 3).value=.bits 32 m
  nValue : (answers 4).value=.bits 32 n
  kValue : (answers 5).value=.bits 32 k

def RawParameters.state (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p)) :
    MachineState := parameterPrefix p thread raw.answers 6

def RawParameters.entry (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p)) :
    MachineState := initialPrefix p thread (raw.state p thread) raw.m raw.n raw.k raw.aPtr raw.bPtr 9

def RawParameters.a0 (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  raw.aPtr+rowProduct p thread raw.k*4

def RawParameters.b0 (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 64 :=
  raw.bPtr+colBytes p thread

def RawParameters.stride (raw : RawParameters) : BitVec 64 := strideBytes raw.n

def RawParameters.finalAddress (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p)) :
    BitVec 64 := outputAddress (rowWord p thread) raw.stride (colBytes p thread) raw.cPtr

def RawParameters.loopEnd (raw : RawParameters) (p : Params) (thread : ThreadCoord (geometry p))
    (history : List IterationData) : MachineState :=
  historyState p thread (raw.entry p thread) raw.k (raw.a0 p thread) (raw.b0 p thread) raw.stride history

inductive ThreadOutcome where
  | rowOut
  | colOut
  | active (history : List IterationData) (write : MemoryAccess SymbolicByte)

structure ThreadData where
  parameters : RawParameters
  outcome : ThreadOutcome

def ThreadData.steps (data : ThreadData) : Nat :=
  match data.outcome with
  | .rowOut=>17 | .colOut=>19 | .active ..=>35+9*data.parameters.k.toNat

def ThreadData.finalState (data : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) :
    MachineState :=
  let raw:=data.parameters
  match data.outcome with
  | .rowOut=>exitResult p thread (afterRowGuard p thread (raw.state p thread) raw.m)
  | .colOut=>exitResult p thread (afterColGuard p thread (raw.state p thread) raw.m raw.n)
  | .active history write=>exitResult p thread (outputResult p thread
      (outputPrefix (loopGuarded (raw.loopEnd p thread history) raw.k raw.k.toNat)
        (rowWord p thread) raw.stride (colBytes p thread) raw.cPtr 4) write)

def ThreadData.Valid (data : ThreadData) (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle) : Prop :=
  let raw:=data.parameters
  match data.outcome with
  | .rowOut=>rowInactive p thread raw.m=true
  | .colOut=>rowInactive p thread raw.m=false ∧ colInactive p thread raw.n=true
  | .active history write=>
      rowInactive p thread raw.m=false ∧ colInactive p thread raw.n=false ∧
      history.length=raw.k.toNat ∧
      HistoryValid p thread O (raw.entry p thread) raw.k
        (raw.a0 p thread) (raw.b0 p thread) raw.stride history ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (raw.finalAddress p thread) ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write

def ThreadData.LaunchArguments (data : ThreadData) (p : Params) : Prop :=
  ∀ slot,(data.parameters.answers slot).value=(parameterArguments p slot).value

end ScalarMatmul
