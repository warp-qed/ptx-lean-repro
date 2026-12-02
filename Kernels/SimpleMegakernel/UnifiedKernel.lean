import Common.PTX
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


def memory (p : Params) : MemoryEnvironment:=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .global 0=>
      if p.counter ≤ address.offset.toNat ∧ address.offset.toNat<p.counter+4 then some ⟨0,address.offset.toNat-p.counter⟩
      else if p.x ≤ address.offset.toNat ∧ address.offset.toNat<p.x+4 then some ⟨1,address.offset.toNat-p.x⟩
      else if p.y ≤ address.offset.toNat ∧ address.offset.toNat<p.y+4 then some ⟨2,address.offset.toNat-p.y⟩
      else none
    | .kernelParam 0 0=>if address.offset.toNat<24 then some ⟨3,address.offset.toNat⟩ else none
    | _=>none⟩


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


def parameterPointer (p : Params) (index : Nat) : BitVec 64:=
  BitVec.ofNat 64 (if index=0 then p.counter else if index=1 then p.x else p.y)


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
  {result with query := s.query+1}.write dst (.bits 64 value)


def state (t : Tid) : MachineState := MachineState.initial geometry (coord t)


def afterA (t : Tid) (a : BitVec 64) : MachineState := parameterResult (state t) t 0 3 a


def afterB (t : Tid) (a b : BitVec 64) : MachineState := parameterResult (afterA t a) t 1 4 b


def afterC (t : Tid) (a b c : BitVec 64) : MachineState := parameterResult (afterB t a b) t 2 5 c


def prefixPointer (a b c : BitVec 64) (slot : Fin 3) : BitVec 64 :=
  if slot.val=0 then a else if slot.val=1 then b else c


def parameterEvent (t : Tid) (slot : Fin 3) (value : BitVec 64) : Event SymbolicByte :=
  ⟨.program ⟨thread t,slot.val+1,0,0⟩,.memory
    ⟨.gpuThread (thread t),.load,⟨.weak,none,.generic⟩,some (parameterAccess slot value),none⟩⟩

end SimpleMegakernel.Unified
