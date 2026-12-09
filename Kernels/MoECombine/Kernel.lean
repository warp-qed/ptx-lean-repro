import Common.Proof
import Frontend.Parameters
import Kernels.MoEPipeline.ArenaObservationProof
import Kernels.MoECombine.Ptx
namespace MoECombine
open PTX.Model
structure Params where
  arena : MoEPipeline.Arena
  launch : LaunchId
  grid : Dim3
  block : Dim3
def geometry (p : Params) : LaunchGeometry := ⟨p.launch,p.grid,p.block,⟨1,1,1⟩⟩
def parameterSymbols : List Source.AddressSymbol :=
  [⟨"E0",64,0⟩,⟨"E1",64,8⟩,⟨"Y",64,16⟩,⟨"N",64,24⟩,⟨"H",64,28⟩]
noncomputable def program : List Instruction :=
  (Source.decodeFlatEntryBody Kernels.MoECombine.Source.sourceFunction0 parameterSymbols).toOption.get
    (by decide)
def parameterPointer (p : Params) (slot : Fin 3) : BitVec 64 :=
  p.arena.pointer (match slot with | ⟨0,_⟩=>6 | ⟨1,_⟩=>7 | ⟨2,_⟩=>8)
def parameterByte (p : Params) (byte : Fin 32) : SymbolicByte :=
  if before : byte.val<24 then
    integerBytes 8 (parameterPointer p ⟨byte.val/8,by omega⟩) ⟨byte.val%8,by omega⟩
  else if afterN : byte.val<28 then integerBytes 4 p.arena.n ⟨byte.val-24,by omega⟩
  else integerBytes 4 p.arena.h ⟨byte.val-28,by omega⟩
def memory (p : Params) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .kernelParam device grid=>
      if device=p.launch.device ∧ grid=p.launch.grid ∧ address.offset.toNat<32
      then some ⟨3,address.offset.toNat⟩ else none
    | _=>p.arena.globalLayout address,EntryParameters.imageOfBytes p.launch 32 (parameterByte p)⟩
noncomputable def kernel (p : Params) (profile : MachineProfile) (initial : InitialMemory) : KernelLaunch :=
  ⟨program,geometry p,profile,memory p,initial⟩
structure Pre (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) : Prop where
  arenaValid : p.arena.Valid
  sameDevice : p.launch.device=p.arena.device
  geometry : (geometry p).structuralValidity
  gridZ : p.grid.z=1
  blockZ : p.block.z=1
  rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y
  columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x
  rowNoWrap : p.grid.y*p.block.y≤2^32
  columnNoWrap : p.grid.x*p.block.x≤2^32
  parameters : ∀ byte : Fin 32,initial ⟨3,byte.val⟩=parameterByte p byte
  first : ∀ i : Fin p.arena.n.toNat,∀ j : Fin p.arena.h.toNat,∀ byte : Fin 4,
    initial ⟨7,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩=realBytes .f32 (first i j) byte
  second : ∀ i : Fin p.arena.n.toNat,∀ j : Fin p.arena.h.toNat,∀ byte : Fin 4,
    initial ⟨8,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩=realBytes .f32 (second i j) byte
noncomputable def Post (p : Params)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (final : InitialMemory) : Prop :=
  ∀ i : Fin p.arena.n.toNat,∀ j : Fin p.arena.h.toNat,∀ byte : Fin 4,
    final ⟨9,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩=realBytes .f32 (first i j+second i j) byte
end MoECombine
