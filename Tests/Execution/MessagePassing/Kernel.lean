import Common.Proof
import Frontend.Entry
import Tests.Execution.MessagePassing.Source

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨2,1,1⟩,⟨1,1,1⟩⟩
def coord (index : Fin 2) : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
    ⟨index,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def thread (index : Fin 2) : ThreadId := geometry.threadId (coord index)

def weak : MemoryAttributes := ⟨.weak,none,.generic⟩
def release : MemoryAttributes := ⟨.release,some .gpu,.generic⟩
def acquire : MemoryAttributes := ⟨.acquire,some .gpu,.generic⟩
def address (cell : Fin 2) : MemoryOperand := ⟨.immediate (.bits 64 (BitVec.ofNat 64 (4*cell.val))),0⟩
def program : List Instruction :=
  [⟨none,.scalar (.move (.unsigned .w32) 0 (.special .tidX))⟩,
   ⟨none,.scalar (.compare .eq (.unsigned .w32) 3 none (.register 0) (.immediate (.bits 32 0)) none)⟩,
   ⟨some ⟨3,false⟩,.scalar (.branch 6)⟩,
   ⟨none,.load ⟨.unsigned .w32,.global,acquire,1,address 1⟩⟩,
   ⟨none,.load ⟨.unsigned .w32,.global,weak,2,address 0⟩⟩,
   ⟨none,.scalar .exit⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 1 (.immediate (.bits 32 42)))⟩,
   ⟨none,.store ⟨.unsigned .w32,.global,weak,.register 1,address 0⟩⟩,
   ⟨none,.scalar (.move (.unsigned .w32) 1 (.immediate (.bits 32 1)))⟩,
   ⟨none,.store ⟨.unsigned .w32,.global,release,.register 1,address 1⟩⟩,
   ⟨none,.scalar .exit⟩]


def memory : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,
    fun a => if a.space = .global 0 ∧ a.offset.toNat < 8 then some ⟨0,a.offset.toNat⟩ else none,
    fun _ => none⟩
def profile : MachineProfile := {signedDivisionRounding := .towardZero}
abbrev kernel : KernelLaunch := ⟨program,geometry,profile,memory,fun _ => .bits 0⟩

def access (cell : Fin 2) (value : BitVec 32) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,BitVec.ofNat 64 (4*cell.val),4,by decide,by
      have bound := cell.isLt
      simp only [BitVec.toNat_ofNat]
      omega⟩,integerBytes 4 value⟩
def dataWrite : MemoryOperation SymbolicByte :=
  ⟨.gpuThread (thread 0),.store,weak,none,some (access 0 42)⟩
def flagWrite : MemoryOperation SymbolicByte :=
  ⟨.gpuThread (thread 0),.store,release,none,some (access 1 1)⟩
def flagRead (value : BitVec 32) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread (thread 1),.load,acquire,some (access 1 value),none⟩
def dataRead (value : BitVec 32) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread (thread 1),.load,weak,some (access 0 value),none⟩

theorem source_decodes :
    Source.decodeFlatEntryBody PTX.Tests.MessagePassingSource.sourceFunction0 [] = .ok program := rfl

#print axioms source_decodes
end PTX.Model.Tests.MessagePassing
