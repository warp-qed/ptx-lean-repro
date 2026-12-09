import Common.Proof
import Frontend.Parameters
import Kernels.MoEPipeline.ArenaObservationProof
namespace MoERouting
open PTX.Model
abbrev Word := BitVec 32

structure Auxiliary where
  d : BitVec 32
  h : BitVec 32
  pointer : Fin 6 → BitVec 64

structure Params where
  launch : LaunchId
  grid : Nat
  block : Nat
  n : Word
  score0 : BitVec 64
  score1 : BitVec 64
  route : BitVec 64
  auxiliary : Auxiliary

inductive Buffer where
  | score0 | score1 | route
  deriving DecidableEq, Repr

def allocation : Buffer → Nat
  | .score0=>0 | .score1=>1 | .route=>2
def Params.pointer (p : Params) : Buffer → BitVec 64
  | .score0=>p.score0 | .score1=>p.score1 | .route=>p.route

def Params.arena (p : Params) : MoEPipeline.Arena :=
  ⟨p.launch.device,p.n,p.auxiliary.d,p.auxiliary.h,fun buffer=>
    match buffer with
    | ⟨0,_⟩=>p.score0
    | ⟨1,_⟩=>p.score1
    | ⟨2,_⟩=>p.route
    | ⟨n+3,h⟩=>p.auxiliary.pointer ⟨n,by omega⟩⟩

def geometry (p : Params) : LaunchGeometry :=
  ⟨p.launch,⟨p.grid,1,1⟩,⟨p.block,1,1⟩,⟨1,1,1⟩⟩
def index (p : Params) (t : ThreadCoord (geometry p)) : Nat :=
  t.block.x.val*p.block+t.localThread.x.val

/-- Top-1 over the supplied two scores. Equal scores choose expert zero. -/
noncomputable def selected (left right : ℝ) : Fin 2 :=
  if right≤left then 0 else 1
noncomputable def routeWord (left right : ℝ) : Word :=
  BitVec.ofNat 32 (selected left right).val

def parameterSymbols : List Source.AddressSymbol :=
  [⟨"Score0",64,0⟩,⟨"Score1",64,8⟩,⟨"Route",64,16⟩,⟨"N",64,24⟩]
def parameterByte (p : Params) (i : Fin 28) : SymbolicByte :=
  if h : i.val<8 then integerBytes 8 p.score0 ⟨i.val,h⟩
  else if h : i.val<16 then integerBytes 8 p.score1 ⟨i.val-8,by omega⟩
  else if h : i.val<24 then integerBytes 8 p.route ⟨i.val-16,by omega⟩
  else integerBytes 4 p.n ⟨i.val-24,by omega⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .kernelParam device grid=>
      if device=p.launch.device ∧ grid=p.launch.grid ∧ address.offset.toNat<32 then
        some ⟨3,address.offset.toNat⟩ else none
    | _=>p.arena.globalLayout address,EntryParameters.imageOfBytes p.launch 28 (parameterByte p)⟩

structure Pre (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) : Prop where
  geometry : (geometry p).structuralValidity
  coverage : p.n.toNat≤p.grid*p.block
  indexNoWrap : p.grid*p.block≤2^32
  aligned : ∀ buffer,0<p.n.toNat → (p.pointer buffer).toNat%4=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat≤2^64
  disjoint : ∀ first second,first≠second →
    p.n.toNat=0 ∨ (p.pointer first).toNat+4*p.n.toNat≤(p.pointer second).toNat ∨
      (p.pointer second).toNat+4*p.n.toNat≤(p.pointer first).toNat
  parameters : ∀ i : Fin 28,initial ⟨3,i.val⟩=parameterByte p i
  input0 : ∀ i : Fin p.n.toNat,∀ byte : Fin 4,
    initial ⟨0,4*i.val+byte.val⟩=realBytes .f32 (score0 i) byte
  input1 : ∀ i : Fin p.n.toNat,∀ byte : Fin 4,
    initial ⟨1,4*i.val+byte.val⟩=realBytes .f32 (score1 i) byte

  arenaValid : p.arena.Valid

noncomputable def Post (p : Params) (score0 score1 : Fin p.n.toNat → ℝ)
    (final : InitialMemory) : Prop :=
  ∀ i : Fin p.n.toNat,∀ byte : Fin 4,
    final ⟨2,4*i.val+byte.val⟩=integerBytes 4 (routeWord (score0 i) (score1 i)) byte

def paramLoad (type : ScalarType) (dst offset : Nat) : Instruction :=
  ⟨none,.load ⟨type,.param,⟨.weak,none,.generic⟩,dst,
    ⟨.immediate (.bits 64 (BitVec.ofNat 64 offset)),0⟩⟩⟩
def program : List Instruction :=
  [paramLoad (.unsigned .w64) 7 0,paramLoad (.unsigned .w64) 8 8,
   paramLoad (.unsigned .w64) 9 16,paramLoad (.unsigned .w32) 1 24,
   ⟨none,.scalar (.move (.unsigned .w32) 2 (.special .ctaidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 3 (.special .ntidX))⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 4 (.special .tidX))⟩,
   ⟨none,.scalar (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4))⟩,
   ⟨none,.scalar (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none)⟩,
   ⟨some ⟨0,false⟩,.scalar (.branch 19)⟩,
   ⟨none,.scalar (.product .wide false .w32 10 (.register 5) (.immediate (.bits 32 4)))⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 11 (.register 7) (.register 10))⟩,
   ⟨none,.load ⟨.float .f32,.global,⟨.weak,none,.generic⟩,12,⟨.register 11,0⟩⟩⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 11 (.register 8) (.register 10))⟩,
   ⟨none,.load ⟨.float .f32,.global,⟨.weak,none,.generic⟩,13,⟨.register 11,0⟩⟩⟩,
   ⟨none,.scalar (.compare .ge (.float .f32) 0 none (.register 12) (.register 13) none)⟩,
   ⟨none,.scalar (.select (.unsigned .w32) 6 (.immediate (.bits 32 0))
      (.immediate (.bits 32 1)) ⟨0,false⟩)⟩,
   ⟨none,.scalar (.integerBinary .add false .w64 11 (.register 9) (.register 10))⟩,
   ⟨none,.store ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,.register 6,⟨.register 11,0⟩⟩⟩,
   ⟨none,.scalar .exit⟩]

def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry p,profile,memory p,initial⟩

noncomputable def initialFor (p : Params) (score0 score1 : Fin p.n.toNat → ℝ)
    (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=0 then
    if h : byte.offset<4*p.n.toNat then
      realBytes .f32 (score0 ⟨byte.offset/4,by omega⟩) ⟨byte.offset%4,by change byte.offset%4<4;omega⟩ else other byte
  else if byte.allocation=1 then
    if h : byte.offset<4*p.n.toNat then
      realBytes .f32 (score1 ⟨byte.offset/4,by omega⟩) ⟨byte.offset%4,by change byte.offset%4<4;omega⟩ else other byte
  else if byte.allocation=3 then
    if h : byte.offset<28 then parameterByte p ⟨byte.offset,h⟩ else other byte
  else other byte

def demoParams : Params := ⟨⟨0,10⟩,1,32,3,4096,8192,12288,⟨2,2,fun i=>BitVec.ofNat 64 (4096*(i.val+4))⟩⟩
end MoERouting
