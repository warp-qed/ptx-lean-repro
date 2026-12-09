import Common.Proof
import Frontend.Parameters

namespace Elementwise
open PTX.Model
abbrev Word := BitVec 32

structure Params where
  launch : LaunchId
  grid : Nat
  block : Nat
  n : Word
  x : BitVec 64
  y : BitVec 64
  deriving Repr

inductive Buffer where
  | x | y
  deriving DecidableEq, Repr

def Params.pointer (p : Params) : Buffer → BitVec 64
  | .x=>p.x | .y=>p.y
def allocation : Buffer → Nat
  | .x=>0 | .y=>1

def geometry (p : Params) : LaunchGeometry :=
  ⟨p.launch,⟨p.grid,1,1⟩,⟨p.block,1,1⟩,⟨1,1,1⟩⟩

def index (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  thread.block.x.val*p.block+thread.localThread.x.val

def parameterSymbols : List PTX.Model.Source.AddressSymbol :=
  [⟨"x",64,0⟩,⟨"y",64,8⟩,⟨"n",64,16⟩,⟨"alpha",64,20⟩,⟨"beta",64,24⟩]

def paramLoad (type : ScalarType) (dst offset : Nat) : Instruction :=
  ⟨none,.load ⟨type,.param,⟨.weak,none,.generic⟩,dst,
    ⟨.immediate (.bits 64 (BitVec.ofNat 64 offset)),0⟩⟩⟩

/-- Actual 18-instruction body. All five parameters remain byte loads.
No pointer value, alpha/beta, input value or output is injected into code. -/
def program : List Instruction :=
  [paramLoad (.unsigned .w64) 6 0,
   paramLoad (.unsigned .w64) 7 8,
   paramLoad (.unsigned .w32) 1 16,
   paramLoad (.float .f32) 11 20,
   paramLoad (.float .f32) 12 24,
   ⟨none,.scalar (.move (.unsigned .w32) 2 (.special .ctaidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 3 (.special .ntidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 4 (.special .tidX))⟩,
   ⟨none,.scalar (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4))⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 17)⟩,
   ⟨none,.scalar (.product .wide false .w32 8 (.register 5) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 9 (.register 6) (.register 8))⟩,
   ⟨none,.load ⟨.float .f32,.global,⟨.weak,none,.generic⟩,13,⟨.register 9,0⟩⟩⟩,
   ⟨none,.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 14
      (.register 11) (.register 13) (.register 12))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 10 (.register 7) (.register 8))⟩,
   ⟨none,.store ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 14,⟨.register 10,0⟩⟩⟩,
   ⟨none,.scalar .exit⟩]

def memory {initial : InitialMemory} (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .global device=>
      if device=p.launch.device then
        if p.x.toNat≤address.offset.toNat ∧ address.offset.toNat<p.x.toNat+4*p.n.toNat then
          some ⟨0,address.offset.toNat-p.x.toNat⟩
        else if p.y.toNat≤address.offset.toNat ∧ address.offset.toNat<p.y.toNat+4*p.n.toNat then
          some ⟨1,address.offset.toNat-p.y.toNat⟩
        else none
      else none
    | .kernelParam device grid=>
      if device=p.launch.device ∧ grid=p.launch.grid ∧ address.offset.toNat<32 then
        some ⟨2,address.offset.toNat⟩ else none
    | _=>none,
    EntryParameters.imageOfBytes p.launch 28 (fun i=>initial ⟨2,i.val⟩)⟩

def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry p,profile,memory (initial:=initial) p,initial⟩

noncomputable def parameterByte (p : Params) (alpha beta : ℝ) (i : Fin 28) : SymbolicByte :=
  if hx : i.val<8 then integerBytes 8 p.x ⟨i.val,hx⟩
  else if hy : i.val<16 then integerBytes 8 p.y ⟨i.val-8,by omega⟩
  else if hn : i.val<20 then integerBytes 4 p.n ⟨i.val-16,by omega⟩
  else if ha : i.val<24 then realBytes .f32 alpha ⟨i.val-20,by change i.val-20<4;omega⟩
  else realBytes .f32 beta ⟨i.val-24,by change i.val-24<4;omega⟩

structure Pre (p : Params) (initial : InitialMemory)
    (x : Fin p.n.toNat → ℝ) (alpha beta : ℝ) : Prop where
  geometry : (geometry p).structuralValidity
  coverage : p.n.toNat≤p.grid*p.block
  indexNoWrap : p.grid*p.block≤2^32
  aligned : ∀ buffer,(p.pointer buffer).toNat%4=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat≤2^64
  disjoint : p.x.toNat+4*p.n.toNat≤p.y.toNat ∨ p.y.toNat+4*p.n.toNat≤p.x.toNat
  parameterBytes : ∀ i : Fin 28,initial ⟨2,i.val⟩=parameterByte p alpha beta i
  inputX : ∀ (i : Fin p.n.toNat) (j : Fin 4),
    initial ⟨0,4*i.val+j.val⟩=realBytes .f32 (x i) j

def Post (p : Params) (x : Fin p.n.toNat → ℝ) (alpha beta : ℝ)
    (final : InitialMemory) : Prop :=
  ∀ (i : Fin p.n.toNat) (j : Fin 4),
    final ⟨1,4*i.val+j.val⟩=realBytes .f32 (alpha*x i+beta) j

noncomputable def initialFor (p : Params) (x : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=0 then
    if h : byte.offset<4*p.n.toNat then
      realBytes .f32 (x ⟨byte.offset/4,by omega⟩) ⟨byte.offset%4,by change byte.offset%4<4;omega⟩
    else other byte
  else if byte.allocation=2 then
    if h : byte.offset<28 then parameterByte p alpha beta ⟨byte.offset,h⟩ else other byte
  else other byte

def demoParams : Params := ⟨⟨0,0⟩,1,2,2,4096,8192⟩


abbrev ParameterSlot := Fin 5

def slotOffset (slot : ParameterSlot) : Nat :=
  match slot.val with | 0=>0 | 1=>8 | 2=>16 | 3=>20 | _=>24

def slotSize (slot : ParameterSlot) : Nat := if slot.val<2 then 8 else 4

def slotType (slot : ParameterSlot) : ScalarType :=
  if slot.val<2 then .unsigned .w64 else if slot.val=2 then .unsigned .w32 else .float .f32

def slotDst (slot : ParameterSlot) : Nat :=
  match slot.val with | 0=>6 | 1=>7 | 2=>1 | 3=>11 | _=>12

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
    if h : n<5 then
      let slot : ParameterSlot:=⟨n,h⟩
      let answer:=answers slot
      parameterResult p thread previous slot answer.value answer.encoded answer.size
    else previous

def outputThread (p : Params) (hpositive : 0<p.block)
    (hcoverage : p.n.toNat≤p.grid*p.block) (i : Fin p.n.toNat) :
    ThreadCoord (geometry p) :=
  ⟨⟨⟨i.val/p.block,by
        apply (Nat.div_lt_iff_lt_mul hpositive).mpr
        exact lt_of_lt_of_le i.isLt hcoverage⟩,⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩⟩,
    ⟨⟨i.val%p.block,Nat.mod_lt _ hpositive⟩,⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩⟩⟩

def afterBlock (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  s.advance.write 2 (.bits 32 (BitVec.ofNat 32 thread.block.x.val))

def afterBlockSize (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (afterBlock p thread s).advance.write 3 (.bits 32 (BitVec.ofNat 32 p.block))

def afterLocal (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (afterBlockSize p thread s).advance.write 4 (.bits 32 (BitVec.ofNat 32 thread.localThread.x.val))

def afterIndex (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (afterLocal p thread s).advance.write 5 (.bits 32
    (BitVec.ofNat 32 thread.block.x.val * BitVec.ofNat 32 p.block+
      BitVec.ofNat 32 thread.localThread.x.val))

def indexWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.block.x.val * BitVec.ofNat 32 p.block+
    BitVec.ofNat 32 thread.localThread.x.val

def inactive (p : Params) (thread : ThreadCoord (geometry p)) (n : BitVec 32) : Bool :=
  integerCompare .ge false (indexWord p thread) n

def afterCompare (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) : MachineState :=
  (afterIndex p thread s).advance.write 0 (.predicate (inactive p thread n))

def afterGuard (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) : MachineState :=
  if inactive p thread n then { (afterCompare p thread s n).advance with pc:=17 }
  else (afterCompare p thread s n).advance

def exitResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  { s.advance with
    status:=.exited
    events:=s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.threadExit⟩] }

def afterOffset (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) : MachineState :=
  (afterGuard p thread s n).advance.write 8
    (.bits 64 (BitVec.ofNat 64 ((indexWord p thread).toNat*4)))

def afterInputPointer (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) (xptr : BitVec 64) : MachineState :=
  (afterOffset p thread s n).advance.write 9
    (.bits 64 (xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)))

def inputLoad : ScalarLoad :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,13,⟨.register 9,0⟩⟩

def inputResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (x : ℝ) (access : MemoryAccess SymbolicByte) : MachineState :=
  ({(s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
      with query:=s.query+1}).write 13 (.real .f32 x)

def afterFma (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) (xptr : BitVec 64) (alpha x beta : ℝ) (read : MemoryAccess SymbolicByte) : MachineState :=
  (inputResult p thread (afterInputPointer p thread s n xptr) x read).advance.write 14
    (.real .f32 (alpha*x+beta))

def afterOutputPointer (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (n : BitVec 32) (xptr yptr : BitVec 64) (alpha x beta : ℝ)
    (read : MemoryAccess SymbolicByte) : MachineState :=
  (afterFma p thread s n xptr alpha x beta read).advance.write 10
    (.bits 64 (yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)))

def outputStore : ScalarStore :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register 14,⟨.register 10,0⟩⟩

def outputResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (write : MemoryAccess SymbolicByte) : MachineState :=
  (s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩).advance

end Elementwise
