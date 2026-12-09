import Common.Proof
import Frontend.Parameters
import Kernels.SimpleMegakernel.Ptx

namespace SimpleMegakernel.Unified
open PTX.Model

abbrev Word:=BitVec 32


abbrev Tid:=Fin 2


inductive Cell where
  | counter | x | y
  deriving DecidableEq,Repr


structure Params where
  counter : Nat
  x : Nat
  y : Nat
  deriving DecidableEq,Repr


def Params.base (p : Params) : Cell → Nat
  | .counter=>p.counter | .x=>p.x | .y=>p.y


def allocation : Cell → Nat
  | .counter=>0 | .x=>1 | .y=>2


def geometry : LaunchGeometry:=⟨⟨0,0⟩,⟨2,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩


def coord (t : Tid) : ThreadCoord geometry:=
  ⟨⟨t,⟨0,by decide⟩,⟨0,by decide⟩⟩,⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩


def thread (t : Tid) : ThreadId:=geometry.threadId (coord t)


def parameterSymbols : List PTX.Model.Source.AddressSymbol:=
  [⟨"counter",64,0⟩,⟨"x",64,8⟩,⟨"y",64,16⟩]


def atomicAdd : ScalarAtomic:=
  ⟨.unsigned .w32,.global,⟨.relaxed,some .gpu,.generic⟩,false,some 0,
    ⟨.register 3,0⟩,.immediate (.bits 32 1),none,.add⟩


def program : List Instruction:=
  [⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,3,⟨.immediate (.bits 64 0),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,4,⟨.immediate (.bits 64 8),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,5,⟨.immediate (.bits 64 16),0⟩⟩⟩,
   ⟨none,.atomic atomicAdd⟩,
   ⟨none,.scalar (.compare .eq (.unsigned .w32) 6 none (.register 0) (.immediate (.bits 32 0)) none)⟩,
   ⟨some ⟨6,false⟩,.scalar (.branch 9)⟩,
   ⟨none,.scalar (.compare .eq (.unsigned .w32) 7 none (.register 0) (.immediate (.bits 32 1)) none)⟩,
   ⟨some ⟨7,false⟩,.scalar (.branch 12)⟩,
   ⟨none,.scalar (.branch 14)⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 1 (.immediate (.bits 32 1)))⟩,
   ⟨none,.store ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register 1,⟨.register 4,0⟩⟩⟩,
   ⟨none,.scalar (.branch 14)⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 2 (.immediate (.bits 32 2)))⟩,
   ⟨none,.store ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register 2,⟨.register 5,0⟩⟩⟩,
   ⟨none,.scalar .exit⟩]


def parameterPointer (p : Params) (index : Nat) : BitVec 64:=
  BitVec.ofNat 64 (if index=0 then p.counter else if index=1 then p.x else p.y)


def parameterByte (p : Params) (i : Fin 24) : SymbolicByte :=
  integerBytes 8 (parameterPointer p (i.val/8)) ⟨i.val%8,by omega⟩

def memory (p : Params) : MemoryEnvironment:=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .global 0=>
      if p.counter ≤ address.offset.toNat ∧ address.offset.toNat<p.counter+4 then some ⟨0,address.offset.toNat-p.counter⟩
      else if p.x ≤ address.offset.toNat ∧ address.offset.toNat<p.x+4 then some ⟨1,address.offset.toNat-p.x⟩
      else if p.y ≤ address.offset.toNat ∧ address.offset.toNat<p.y+4 then some ⟨2,address.offset.toNat-p.y⟩
      else none
    | .kernelParam 0 0=>if address.offset.toNat<24 then some ⟨3,address.offset.toNat⟩ else none
    | _=>none,
    EntryParameters.imageOfBytes geometry.launch 24 (parameterByte p)⟩


@[simp] theorem memory_windows (p : Params) : (memory p).addressing.windows=[]:=rfl


def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch:=
  ⟨program,geometry,profile,memory p,initial⟩


structure Pre (p : Params) (initial : InitialMemory) : Prop where
  noWrap : ∀ cell,p.base cell+4 ≤ 2^64
  aligned : ∀ cell,p.base cell%4=0
  disjoint : ∀ first last,first≠last → p.base first+4 ≤ p.base last ∨ p.base last+4 ≤ p.base first
  parameterBytes : ∀ cell (i : Fin 8),initial ⟨3,8*allocation cell+i.val⟩=
    integerBytes 8 (BitVec.ofNat 64 (p.base cell)) i
  counterZero : ∀ i : Fin 4,initial ⟨0,i.val⟩=integerBytes 4 (0 : Word) i


def Post (final : InitialMemory) : Prop:=
  (∀ i : Fin 4,final ⟨0,i.val⟩=integerBytes 4 (2 : Word) i) ∧
  (∀ i : Fin 4,final ⟨1,i.val⟩=integerBytes 4 (1 : Word) i) ∧
  (∀ i : Fin 4,final ⟨2,i.val⟩=integerBytes 4 (2 : Word) i)




def initialFor (p : Params) (other : InitialMemory) : InitialMemory:=fun byte=>
  if byte.allocation=0 ∧ byte.offset<4 then .bits 0
  else if byte.allocation=3 then
    if h : byte.offset<24 then integerBytes 8 (parameterPointer p (byte.offset/8)) ⟨byte.offset%8,by omega⟩
    else other byte
  else other byte


def demoParams : Params:=⟨4096,8192,12288⟩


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


def afterA (t : Tid) (a : BitVec 64) : MachineState := parameterResult (state t) t 0 3 a


def afterB (t : Tid) (a b : BitVec 64) : MachineState := parameterResult (afterA t a) t 1 4 b


def afterC (t : Tid) (a b c : BitVec 64) : MachineState := parameterResult (afterB t a b) t 2 5 c


def prefixPointer (a b c : BitVec 64) (slot : Fin 3) : BitVec 64 :=
  if slot.val=0 then a else if slot.val=1 then b else c


def parameterEvent (t : Tid) (slot : Fin 3) (value : BitVec 64) : Event SymbolicByte :=
  ⟨.program ⟨thread t,slot.val+1,0,0⟩,.memory
    ⟨.gpuThread (thread t),.load,⟨.weak,none,.generic⟩,some (parameterAccess slot value),none⟩⟩



def atomicResult (s : MachineState) (t : Tid) (ticket : Word)
    (read write : MemoryAccess SymbolicByte) : MachineState:=
  let result:=(s.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t),.atomic,⟨.relaxed,some .gpu,.generic⟩,some read,some write⟩).advance
  {result with query:=s.query+1}.write 0 (.bits 32 ticket)


def afterAtomic (t : Tid) (a b c : BitVec 64) (ticket : Word)
    (read write : MemoryAccess SymbolicByte) : MachineState:=
  atomicResult (afterC t a b c) t ticket read write


def beforeJobX (t : Tid) (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte) : MachineState:=
  let tested:=(afterAtomic t a b c ticket read write).advance.write 6 (.predicate true)
  let taken:={tested.advance with pc:=9}
  taken.advance.write 1 (.bits 32 (1 : Word))


def beforeJobY (t : Tid) (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte) : MachineState:=
  let testedZero:=(afterAtomic t a b c ticket read write).advance.write 6 (.predicate false)
  let notTaken:=testedZero.advance
  let testedOne:=notTaken.advance.write 7 (.predicate true)
  let taken:={testedOne.advance with pc:=12}
  taken.advance.write 2 (.bits 32 (2 : Word))


def beforeNoJobExit (t : Tid) (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte) : MachineState:=
  let testedZero:=(afterAtomic t a b c ticket read write).advance.write 6 (.predicate (ticket==0))
  let notTaken:=testedZero.advance
  let testedOne:=notTaken.advance.write 7 (.predicate (ticket==1))
  let notTakenOne:=testedOne.advance
  {notTakenOne.advance with pc:=14}


def afterZeroTest (t : Tid) (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte) : MachineState:=
  (afterAtomic t a b c ticket read write).advance.write 6 (.predicate (ticket==0))


def afterZeroFallthrough (t : Tid) (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte) : MachineState:=
  (afterZeroTest t a b c ticket read write).advance


def afterOneTest (t : Tid) (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte) : MachineState:=
  (afterZeroFallthrough t a b c ticket read write).advance.write 7 (.predicate (ticket==1))


def afterOneFallthrough (t : Tid) (a b c : BitVec 64) (ticket : Word) (read write : MemoryAccess SymbolicByte) : MachineState:=
  (afterOneTest t a b c ticket read write).advance


def jobStore (src ptr : Register) : ScalarStore:=
  ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register src,⟨.register ptr,0⟩⟩


def storeResult (s : MachineState) (t : Tid) (access : MemoryAccess SymbolicByte) : MachineState:=
  (s.emitMemory geometry (coord t)
    ⟨.gpuThread (thread t),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance


def exitResult (s : MachineState) (t : Tid) : MachineState:=
  {s.advance with
    status:=.exited
    events:=s.events++[⟨.program ⟨thread t,s.instruction,0,0⟩,.threadExit⟩]}


inductive JobOutcome where
  | x (access : MemoryAccess SymbolicByte)
  | y (access : MemoryAccess SymbolicByte)
  | noJob


structure ThreadData where
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  ticket : Word
  read : MemoryAccess SymbolicByte
  write : MemoryAccess SymbolicByte
  outcome : JobOutcome


def ThreadData.valid (d : ThreadData) (p : Params) (t : Tid) : Prop:=
  MachineState.makeMemoryAccess (memory p) (thread t) .global d.a
    ⟨4,by decide,integerBytes 4 d.ticket⟩ 4=.ok d.read ∧
  MachineState.makeMemoryAccess (memory p) (thread t) .global d.a
    ⟨4,by decide,integerBytes 4 (d.ticket+1)⟩ 4=.ok d.write ∧
  match d.outcome with
  | .x access=>d.ticket=0 ∧ MachineState.makeMemoryAccess (memory p) (thread t) .global d.b
      ⟨4,by decide,integerBytes 4 (1 : Word)⟩ 4=.ok access
  | .y access=>d.ticket=1 ∧ MachineState.makeMemoryAccess (memory p) (thread t) .global d.c
      ⟨4,by decide,integerBytes 4 (2 : Word)⟩ 4=.ok access
  | .noJob=>d.ticket≠0 ∧ d.ticket≠1


def ThreadData.matchesLaunchAndQueries (d : ThreadData) (p : Params) (O : Oracle) : Prop:=
  d.a=parameterPointer p 0 ∧ d.b=parameterPointer p 1 ∧ d.c=parameterPointer p 2 ∧
  O 0=.scalar (.bits 32 d.ticket)


def afterXStore (t : Tid) (a b c : BitVec 64) (ticket : Word)
    (read write access : MemoryAccess SymbolicByte) : MachineState:=
  storeResult (beforeJobX t a b c ticket read write) t access


def afterXJump (t : Tid) (a b c : BitVec 64) (ticket : Word)
    (read write access : MemoryAccess SymbolicByte) : MachineState:=
  {(afterXStore t a b c ticket read write access).advance with pc:=14}


def afterYStore (t : Tid) (a b c : BitVec 64) (ticket : Word)
    (read write access : MemoryAccess SymbolicByte) : MachineState:=
  storeResult (beforeJobY t a b c ticket read write) t access


def ThreadData.final (d : ThreadData) (t : Tid) : MachineState:=
  match d.outcome with
  | .x access=>exitResult (afterXJump t d.a d.b d.c d.ticket d.read d.write access) t
  | .y access=>exitResult (afterYStore t d.a d.b d.c d.ticket d.read d.write access) t
  | .noJob=>exitResult (beforeNoJobExit t d.a d.b d.c d.ticket d.read d.write) t


def atomicOperation (t : Tid) (read write : MemoryAccess SymbolicByte) : MemoryOperation SymbolicByte:=
  ⟨.gpuThread (thread t),.atomic,⟨.relaxed,some .gpu,.generic⟩,some read,some write⟩


def atomicEvent (t : Tid) (read write : MemoryAccess SymbolicByte) : Event SymbolicByte:=
  ⟨.program ⟨thread t,4,0,0⟩,.memory (atomicOperation t read write)⟩


def storeOperation (t : Tid) (access : MemoryAccess SymbolicByte) : MemoryOperation SymbolicByte:=
  ⟨.gpuThread (thread t),.store,⟨.weak,none,.generic⟩,none,some access⟩


def storeEvent (t : Tid) (index : Nat) (access : MemoryAccess SymbolicByte) : Event SymbolicByte:=
  ⟨.program ⟨thread t,index,0,0⟩,.memory (storeOperation t access)⟩


def ThreadData.exitIndex (d : ThreadData) : Nat:=
  match d.outcome with | .y _=>11 | _=>10


def exitEvent (t : Tid) (index : Nat) : Event SymbolicByte:=
  ⟨.program ⟨thread t,index,0,0⟩,.threadExit⟩


def ThreadData.events (d : ThreadData) (t : Tid) : List (Event SymbolicByte):=
  [⟨.program ⟨thread t,0,0,0⟩,.threadStart⟩,parameterEvent t 0 d.a,parameterEvent t 1 d.b,
    parameterEvent t 2 d.c,atomicEvent t d.read d.write]++
  (match d.outcome with
    | .x access=>[storeEvent t 8 access]
    | .y access=>[storeEvent t 10 access]
    | .noJob=>[])++[exitEvent t d.exitIndex]


def parameterOperation (t : Tid) (slot : Fin 3) (value : BitVec 64) : MemoryOperation SymbolicByte:=
  ⟨.gpuThread (thread t),.load,⟨.weak,none,.generic⟩,some (parameterAccess slot value),none⟩


def AlignedGlobal4 (access : MemoryAccess SymbolicByte) : Prop :=
  access.footprint.space=.global 0 ∧ access.footprint.size=4 ∧ access.footprint.base.toNat%4=0


def cellAddress (p : Params) (cell : Cell) : BitVec 64:=BitVec.ofNat 64 (p.base cell)

theorem cellAddress_nat (p : Params) (cell : Cell) (bound : p.base cell+4 ≤ 2^64) :
    (cellAddress p cell).toNat=p.base cell := Nat.mod_eq_of_lt (by omega)

def cellAccess (p : Params) (cell : Cell) (value : Word) (bound : p.base cell+4 ≤ 2^64) : MemoryAccess SymbolicByte:=
  ⟨⟨.global 0,cellAddress p cell,4,by decide,by rw [cellAddress_nat p cell bound];exact bound⟩,integerBytes 4 value⟩


def counterEvent (p : Params) (initial : InitialMemory) (pre : Pre p initial) (t : Tid) (ticket : Word) : Event SymbolicByte:=
  atomicEvent t (cellAccess p .counter ticket (pre.noWrap .counter))
    (cellAccess p .counter (ticket+1) (pre.noWrap .counter))


def jobTicket : Cell → Word | .x=>0 | _=>1
def jobValue : Cell → Word | .x=>1 | _=>2
def jobIndex : Cell → Nat | .x=>8 | _=>10
def jobOutcome (cell : Cell) (access : MemoryAccess SymbolicByte) : JobOutcome :=
  if cell=.x then .x access else .y access


end SimpleMegakernel.Unified
