import Common.Proof
import Frontend.Parameters
import Kernels.MoEPipeline.ArenaObservationProof
import Kernels.MoEExperts.Ptx
namespace MoEExperts
open PTX.Model
structure Params where
  arena : MoEPipeline.Arena
  launch : LaunchId
  grid : Dim3
  block : Dim3
def geometry (p : Params) : LaunchGeometry := ⟨p.launch,p.grid,p.block,⟨1,1,1⟩⟩

def parameterSymbols : List Source.AddressSymbol :=
  [⟨"Route",64,0⟩,⟨"X",64,8⟩,⟨"W0",64,16⟩,⟨"W1",64,24⟩,⟨"E0",64,32⟩,
   ⟨"E1",64,40⟩,⟨"N",64,48⟩,⟨"D",64,52⟩,⟨"H",64,56⟩]
/-- Source decoding must succeed to construct the program; unsupported source
cannot be replaced by an empty fallback. Lean checks the success proof. -/
noncomputable def program : List Instruction :=
  (Source.decodeFlatEntryBody Kernels.MoEExperts.Source.sourceFunction0 parameterSymbols).toOption.get
    (by decide)

def parameterPointer (p : Params) (slot : Fin 6) : BitVec 64 :=
  p.arena.pointer (match slot with
    | ⟨0,_⟩=>2 | ⟨1,_⟩=>3 | ⟨2,_⟩=>4 | ⟨3,_⟩=>5 | ⟨4,_⟩=>6 | ⟨5,_⟩=>7)
def parameterByte (p : Params) (byte : Fin 60) : SymbolicByte :=
  if before : byte.val<48 then
    integerBytes 8 (parameterPointer p ⟨byte.val/8,by omega⟩) ⟨byte.val%8,by omega⟩
  else if afterN : byte.val<52 then integerBytes 4 p.arena.n ⟨byte.val-48,by omega⟩
  else if afterD : byte.val<56 then integerBytes 4 p.arena.d ⟨byte.val-52,by omega⟩
  else integerBytes 4 p.arena.h ⟨byte.val-56,by omega⟩

def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .kernelParam device grid=>
      if device=p.launch.device ∧ grid=p.launch.grid ∧ address.offset.toNat<64
      then some ⟨3,address.offset.toNat⟩ else none
    | _=>p.arena.globalLayout address,EntryParameters.imageOfBytes p.launch 60 (parameterByte p)⟩
noncomputable def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry p,profile,memory p,initial⟩

structure Pre (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ) : Prop where
  arenaValid : p.arena.Valid
  sameDevice : p.launch.device=p.arena.device
  geometry : (geometry p).structuralValidity
  expertGrids : p.grid.z=2
  expertBlock : p.block.z=1
  rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y
  columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x
  rowNoWrap : p.grid.y*p.block.y≤2^32
  columnNoWrap : p.grid.x*p.block.x≤2^32
  parameters : ∀ byte : Fin 60,initial ⟨3,byte.val⟩=parameterByte p byte
  routes : ∀ i : Fin p.arena.n.toNat,∀ byte : Fin 4,
    initial ⟨2,4*i.val+byte.val⟩=integerBytes 4 (BitVec.ofNat 32 (routes i).val) byte
  inputs : ∀ i : Fin p.arena.n.toNat,∀ k : Fin p.arena.d.toNat,∀ byte : Fin 4,
    initial ⟨4,4*(i.val*p.arena.d.toNat+k.val)+byte.val⟩=realBytes .f32 (inputs i k) byte
  weights : ∀ e : Fin 2,∀ k : Fin p.arena.d.toNat,∀ j : Fin p.arena.h.toNat,∀ byte : Fin 4,
    initial ⟨5+e.val,4*(k.val*p.arena.h.toNat+j.val)+byte.val⟩=realBytes .f32 (weights e k j) byte

noncomputable def Post (p : Params) (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (final : InitialMemory) : Prop :=
  ∀ e : Fin 2,∀ i : Fin p.arena.n.toNat,∀ j : Fin p.arena.h.toNat,∀ byte : Fin 4,
    final ⟨7+e.val,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩=
      realBytes .f32 (MoEPipeline.expertValue p.arena.d.toNat p.arena.h.toNat
        (routes i) e (inputs i) weights j) byte
end MoEExperts
