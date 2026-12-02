import Common.PTX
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

def memory (p : Params) : MemoryEnvironment :=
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
    | _=>none⟩

def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry p,profile,memory p,initial⟩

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
end Elementwise
