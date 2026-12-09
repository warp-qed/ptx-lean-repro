import Common.Proof
import Frontend.Parameters
import Kernels.TwoThreadAdd.Ptx

namespace TwoThreadAdd.Unified
open PTX.Model

abbrev Word := BitVec 32

abbrev Tid := Fin 2


inductive Buffer where
  | a | b | c
  deriving DecidableEq, Repr


structure Params where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr


def Params.base (p : Params) : Buffer → Nat
  | .a => p.a | .b => p.b | .c => p.c


def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨2,1,1⟩,⟨1,1,1⟩⟩

def coord (t : Tid) : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
    ⟨t,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩

def thread (t : Tid) : ThreadId := geometry.threadId (coord t)


def parameterSymbols : List PTX.Model.Source.AddressSymbol :=
  [⟨"a",64,0⟩,⟨"b",64,8⟩,⟨"c",64,16⟩]

/-- These are parameter-slot ADDRESSES, not the loaded pointer values.
The three ld.param instructions read fixed launch bytes and retain their actual events. -/

def program : List Instruction :=
  [⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,5,⟨.immediate (.bits 64 0),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,6,⟨.immediate (.bits 64 8),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,7,⟨.immediate (.bits 64 16),0⟩⟩⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 0 (.special .tidX))⟩,
   ⟨none,.scalar (.product .wide false .w32 8 (.register 0) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 9 (.register 5) (.register 8))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 10 (.register 6) (.register 8))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 11 (.register 7) (.register 8))⟩,
   ⟨none,.load ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,1,⟨.register 9,0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,2,⟨.register 10,0⟩⟩⟩,
   ⟨none,.scalar (.integerBinary .add false .w32 3 (.register 1) (.register 2))⟩,
   ⟨none,.store ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register 3,⟨.register 11,0⟩⟩⟩,
   ⟨none,.scalar .exit⟩]


def parameterPointer (p : Params) (index : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (if index=0 then p.a else if index=1 then p.b else p.c)


def parameterByte (p : Params) (i : Fin 24) : SymbolicByte :=
  integerBytes 8 (parameterPointer p (i.val/8)) ⟨i.val%8,by omega⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun address =>
    match address.space with
    | .global 0 =>
      if p.a ≤ address.offset.toNat ∧ address.offset.toNat<p.a+8 then some ⟨0,address.offset.toNat-p.a⟩
      else if p.b ≤ address.offset.toNat ∧ address.offset.toNat<p.b+8 then some ⟨1,address.offset.toNat-p.b⟩
      else if p.c ≤ address.offset.toNat ∧ address.offset.toNat<p.c+8 then some ⟨2,address.offset.toNat-p.c⟩
      else none
    | .kernelParam 0 0 => if address.offset.toNat<24 then some ⟨3,address.offset.toNat⟩ else none
    | _ => none,
    EntryParameters.imageOfBytes geometry.launch 24 (parameterByte p)⟩


@[simp] theorem memory_windows (p : Params) : (memory p).addressing.windows=[]:=rfl


def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry,profile,memory p,initial⟩


def allocation : Buffer → Nat
  | .a => 0 | .b => 1 | .c => 2


def parameterIndex : Buffer → Nat
  | .a => 0 | .b => 1 | .c => 2

/-- Arbitrary total initial memory is quantified. Only actual input and ABI
parameter bytes are constrained. Output and unused bytes remain arbitrary. -/

structure Pre (p : Params) (initial : InitialMemory) (a b : Tid → Word) : Prop where
  noWrap : ∀ buffer,p.base buffer+8 ≤ 2^64
  aligned : ∀ buffer,p.base buffer%4=0
  disjoint : ∀ first last,first≠last →
    p.base first+8 ≤ p.base last ∨ p.base last+8 ≤ p.base first
  parameterBytes : ∀ buffer (i : Fin 8),
    initial ⟨3,8*parameterIndex buffer+i.val⟩=integerBytes 8 (BitVec.ofNat 64 (p.base buffer)) i
  inputA : ∀ t (i : Fin 4),initial ⟨0,4*t.val+i.val⟩=integerBytes 4 (a t) i
  inputB : ∀ t (i : Fin 4),initial ⟨1,4*t.val+i.val⟩=integerBytes 4 (b t) i


def Post (a b : Tid → Word) (final : InitialMemory) : Prop :=
  ∀ t (i : Fin 4),final ⟨2,4*t.val+i.val⟩=integerBytes 4 (a t+b t) i


def inputByte (input : Tid → Word) (offset : Nat) (fallback : SymbolicByte) : SymbolicByte :=
  if h : offset<8 then
    integerBytes 4 (input ⟨offset/4,by omega⟩) ⟨offset%4,by omega⟩
  else fallback




def initialFor (p : Params) (a b : Tid → Word) (other : InitialMemory) : InitialMemory := fun byte =>
  if byte.allocation=0 then inputByte a byte.offset (other byte)
  else if byte.allocation=1 then inputByte b byte.offset (other byte)
  else if byte.allocation=3 then
    if h : byte.offset<24 then
      integerBytes 8 (parameterPointer p (byte.offset/8)) ⟨byte.offset%8,by omega⟩
    else other byte
  else other byte


def demoParams : Params := ⟨4096,8192,12288⟩


def parameterOffset (slot : Fin 3) : BitVec 64 := BitVec.ofNat 64 (8*slot.val)


theorem parameterOffset_nat (slot : Fin 3) :
    (parameterOffset slot).toNat=8*slot.val := by
  have hs:=slot.isLt
  exact Nat.mod_eq_of_lt (by omega)


def parameterAccess (slot : Fin 3) (value : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 0,parameterOffset slot,8,by decide,
    by rw [parameterOffset_nat];have hs:=slot.isLt;omega⟩,integerBytes 8 value⟩


def parameterLoad (slot : Fin 3) (dst : Register) : ScalarLoad :=
  ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,dst,⟨.immediate (.bits 64 (parameterOffset slot)),0⟩⟩


def parameterResult (s : MachineState) (t : Tid) (slot : Fin 3) (dst : Register) (value : BitVec 64) : MachineState :=
  let op : MemoryOperation SymbolicByte :=
    ⟨.gpuThread (thread t),.load,⟨.weak,none,.generic⟩,some (parameterAccess slot value),none⟩
  let result := (s.emitMemory geometry (coord t) op).advance
  result.write dst (.bits 64 value)


def state (t : Tid) : MachineState := MachineState.initial geometry (coord t)

def afterA (t : Tid) (a : BitVec 64) : MachineState := parameterResult (state t) t 0 5 a

def afterB (t : Tid) (a b : BitVec 64) : MachineState := parameterResult (afterA t a) t 1 6 b

def afterC (t : Tid) (a b c : BitVec 64) : MachineState := parameterResult (afterB t a b) t 2 7 c


def prefixPointer (a b c : BitVec 64) (slot : Fin 3) : BitVec 64 :=
  if slot.val=0 then a else if slot.val=1 then b else c


def parameterEvent (t : Tid) (slot : Fin 3) (value : BitVec 64) : Event SymbolicByte :=
  ⟨.program ⟨thread t,slot.val+1,0,0⟩,.memory
    ⟨.gpuThread (thread t),.load,⟨.weak,none,.generic⟩,some (parameterAccess slot value),none⟩⟩


def offset (t : Tid) : BitVec 64 := BitVec.ofNat 64 (4*t.val)

def afterTid (t : Tid) (a b c : BitVec 64) : MachineState :=
  (afterC t a b c).advance.write 0 (.bits 32 (BitVec.ofNat 32 t.val))

def afterOffset (t : Tid) (a b c : BitVec 64) : MachineState :=
  (afterTid t a b c).advance.write 8 (.bits 64 (offset t))

def afterAddressA (t : Tid) (a b c : BitVec 64) : MachineState :=
  (afterOffset t a b c).advance.write 9 (.bits 64 (a+offset t))

def afterAddressB (t : Tid) (a b c : BitVec 64) : MachineState :=
  (afterAddressA t a b c).advance.write 10 (.bits 64 (b+offset t))

def afterAddressC (t : Tid) (a b c : BitVec 64) : MachineState :=
  (afterAddressB t a b c).advance.write 11 (.bits 64 (c+offset t))




def dataLoad (dst ptr : Register) : ScalarLoad :=
  ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,dst,⟨.register ptr,0⟩⟩


def loadResult (s : MachineState) (t : Tid) (dst : Register) (value : Word)
    (access : MemoryAccess SymbolicByte) : MachineState :=
  let op : MemoryOperation SymbolicByte :=
    ⟨.gpuThread (thread t),.load,⟨.weak,none,.generic⟩,some access,none⟩
  let result := (s.emitMemory geometry (coord t) op).advance
  {result with query := s.query+1}.write dst (.bits 32 value)


def afterInputA (t : Tid) (a b c : BitVec 64) (left : Word)
    (readA : MemoryAccess SymbolicByte) : MachineState :=
  loadResult (afterAddressC t a b c) t 1 left readA


def afterInputB (t : Tid) (a b c : BitVec 64) (left right : Word)
    (readA readB : MemoryAccess SymbolicByte) : MachineState :=
  loadResult (afterInputA t a b c left readA) t 2 right readB


def afterSum (t : Tid) (a b c : BitVec 64) (left right : Word)
    (readA readB : MemoryAccess SymbolicByte) : MachineState :=
  (afterInputB t a b c left right readA readB).advance.write 3 (.bits 32 (left+right))


def storeResult (s : MachineState) (t : Tid) (access : MemoryAccess SymbolicByte) : MachineState :=
  (s.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance


def afterOutput (t : Tid) (a b c : BitVec 64) (left right : Word)
    (readA readB writeC : MemoryAccess SymbolicByte) : MachineState :=
  storeResult (afterSum t a b c left right readA readB) t writeC


def afterExit (t : Tid) (a b c : BitVec 64) (left right : Word)
    (readA readB writeC : MemoryAccess SymbolicByte) : MachineState :=
  let s:=afterOutput t a b c left right readA readB writeC
  {s.advance with
    status := .exited
    events := s.events++[⟨.program ⟨thread t,13,0,0⟩,.threadExit⟩]}


structure ThreadData where
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  left : Word
  right : Word
  readA : MemoryAccess SymbolicByte
  readB : MemoryAccess SymbolicByte
  writeC : MemoryAccess SymbolicByte


def ThreadData.valid (d : ThreadData) (p : Params) (t : Tid) : Prop :=
  MachineState.makeMemoryAccess (memory p) (thread t) .global (d.a+offset t)
    ⟨4,by decide,integerBytes 4 d.left⟩ 4=.ok d.readA ∧
  MachineState.makeMemoryAccess (memory p) (thread t) .global (d.b+offset t)
    ⟨4,by decide,integerBytes 4 d.right⟩ 4=.ok d.readB ∧
  MachineState.makeMemoryAccess (memory p) (thread t) .global (d.c+offset t)
    ⟨4,by decide,integerBytes 4 (d.left+d.right)⟩ 4=.ok d.writeC


def ThreadData.matchesLaunchAndQueries (d : ThreadData) (p : Params) (O : Oracle) : Prop :=
  d.a=parameterPointer p 0 ∧ d.b=parameterPointer p 1 ∧ d.c=parameterPointer p 2 ∧
  O 0=.scalar (.bits 32 d.left) ∧ O 1=.scalar (.bits 32 d.right)


def ThreadData.final (d : ThreadData) (t : Tid) : MachineState :=
  afterExit t d.a d.b d.c d.left d.right d.readA d.readB d.writeC


def dataOperation (t : Tid) (kind : MemoryOperationKind)
    (read write : Option (MemoryAccess SymbolicByte)) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread (thread t),kind,⟨.weak,none,.generic⟩,read,write⟩


def dataEvent (t : Tid) (index : Nat) (kind : MemoryOperationKind)
    (read write : Option (MemoryAccess SymbolicByte)) : Event SymbolicByte :=
  ⟨.program ⟨thread t,index,0,0⟩,.memory (dataOperation t kind read write)⟩


def ThreadData.events (d : ThreadData) (t : Tid) : List (Event SymbolicByte) :=
  [⟨.program ⟨thread t,0,0,0⟩,.threadStart⟩,
   parameterEvent t 0 d.a,parameterEvent t 1 d.b,parameterEvent t 2 d.c,
   dataEvent t 9 .load (some d.readA) none,
   dataEvent t 10 .load (some d.readB) none,
   dataEvent t 12 .store none (some d.writeC),
   ⟨.program ⟨thread t,13,0,0⟩,.threadExit⟩]


def AlignedGlobal4 (access : MemoryAccess SymbolicByte) : Prop :=
  access.footprint.space=.global 0 ∧ access.footprint.size=4 ∧ access.footprint.base.toNat%4=0



def bufferAddress (p : Params) (buffer : Buffer) (t : Tid) : BitVec 64 :=
  BitVec.ofNat 64 (p.base buffer+4*t.val)


theorem bufferAddress_nat (p : Params) (buffer : Buffer) (t : Tid)
    (bound : p.base buffer+8≤2^64) :
    (bufferAddress p buffer t).toNat=p.base buffer+4*t.val := by
  have ht:=t.isLt
  exact Nat.mod_eq_of_lt (by omega)


def bufferAccess (p : Params) (buffer : Buffer) (t : Tid) (value : Word)
    (bound : p.base buffer+8≤2^64) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,bufferAddress p buffer t,4,by decide,
    by rw [bufferAddress_nat p buffer t bound];have ht:=t.isLt;omega⟩,integerBytes 4 value⟩

end TwoThreadAdd.Unified
