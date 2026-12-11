import Frontend.Module
import Tests.Execution.TensorMapHistory.ProducerSource
import Tests.Execution.TensorMapHistory.ConsumerSource
import Common.Proof.Execution.State.TensorMapReplaceDataRules

namespace PTX.Model.Tests.TensorMapHistory

/-- Distinct launch identities with the same persistent global addresses. -/
def geometry (grid : Nat) : LaunchGeometry :=
  ⟨⟨0,grid⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def coord (grid : Nat) : ThreadCoord (geometry grid) :=
  ⟨⟨⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩⟩,
   ⟨⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩⟩⟩
def thread (grid : Nat) : ThreadId := (geometry grid).threadId (coord grid)

def producerSymbols : List Source.AddressSymbol :=
  [⟨"descriptor",64,0⟩,⟨"new_base",64,8⟩]
def consumerSymbols : List Source.AddressSymbol :=
  [⟨"descriptor",64,0⟩,⟨"tile",64,0⟩,⟨"barrier",64,128⟩]

def parameterLoad (dst : Register) (offset : BitVec 64) : Instruction :=
  ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,dst,
    ⟨.immediate (.bits 64 offset),0⟩⟩⟩
def replaceSpec : TensorMapReplaceInstruction :=
  ⟨.global,⟨.register 0,0⟩,.register 1⟩
def producerProgram : List Instruction :=
  [parameterLoad 0 0,parameterLoad 1 8,
   ⟨none,.tensorMapReplace replaceSpec⟩,
   ⟨none,.proxyFence (.tensormapRelease .gpu)⟩,⟨none,.scalar .exit⟩]

def barrierOperand : MemoryOperand := ⟨.immediate (.bits 64 128),0⟩
def tmaSpec : Tma2DInstruction :=
  ⟨⟨.register 0,0⟩,.immediate (.bits 32 0),.immediate (.bits 32 0),
    ⟨.immediate (.bits 64 0),0⟩,.sharedCTA,barrierOperand,.sharedCTA,none⟩
def barrierInit : MBarrierInstruction :=
  ⟨.sharedCTA,barrierOperand,.relaxed,.cta,.initialize .v0 (.immediate (.bits 32 1))⟩
def barrierArrive : MBarrierInstruction :=
  ⟨.sharedCTA,barrierOperand,.release,.cta,
    .arrive (.immediate (.bits 32 1)) false (some (.immediate (.bits 32 16))) false none⟩
def barrierWait : MBarrierInstruction :=
  ⟨.sharedCTA,barrierOperand,.acquire,.cta,
    .wait .primary true (.immediate (.bits 32 0)) 3 none true none⟩
def barrierInval : MBarrierInstruction :=
  ⟨.sharedCTA,barrierOperand,.relaxed,.cta,.invalidate⟩
def consumerProgram : List Instruction :=
  [parameterLoad 0 0,
   ⟨none,.proxyFence (.tensormapAcquire .gpu ⟨.register 0,0⟩)⟩,
   ⟨none,.mbarrier barrierInit⟩,⟨none,.proxyFence (.async .sharedCTA)⟩,
   ⟨none,.mbarrier barrierArrive⟩,⟨none,.tma2D tmaSpec⟩,
   ⟨none,.mbarrier barrierWait⟩,
   ⟨some ⟨3,true⟩,.scalar (.branch 6)⟩,
   ⟨none,.load ⟨.unsigned .w64,.sharedCTA,⟨.weak,none,.generic⟩,1,⟨.immediate (.bits 64 0),0⟩⟩⟩,
   ⟨none,.load ⟨.unsigned .w64,.sharedCTA,⟨.weak,none,.generic⟩,2,⟨.immediate (.bits 64 0),8⟩⟩⟩,
   ⟨none,.mbarrier barrierInval⟩,⟨none,.scalar .exit⟩]

/-- Persistent descriptor and old/new tensor allocations are disjoint.
The parameter and shared allocation numbers are launch-private. -/
def memory (grid : Nat) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun a=>
    match a.space with
    | .global 0=>
      if 256≤a.offset.toNat ∧ a.offset.toNat<384 then some ⟨0,a.offset.toNat-256⟩
      else if 512≤a.offset.toNat ∧ a.offset.toNat<528 then some ⟨1,a.offset.toNat-512⟩
      else if 1024≤a.offset.toNat ∧ a.offset.toNat<1040 then some ⟨2,a.offset.toNat-1024⟩
      else none
    | .kernelParam 0 launch=>
      if launch=grid ∧ a.offset.toNat<16 then some ⟨3+2*grid,a.offset.toNat⟩ else none
    | .shared owner=>
      if owner=(thread grid).cta ∧ a.offset.toNat<136 then some ⟨4+2*grid,a.offset.toNat⟩ else none
    | _=>none,
    EntryParameters.imageOfBytes (geometry grid).launch 16 fun i=>
      integerBytes 8 (if i.val<8 then (256 : BitVec 64) else 1024)
        ⟨i.val%8,by omega⟩⟩

def oldMap : TensorMap2D := ⟨.u64,512,2,1,16,2,1,1,.none⟩
def newMap : TensorMap2D := {oldMap with base:=1024}

def producerOracle (old : TensorMap2D) : Oracle := fun _=>.tensorMap2D old
/-- This is one proposed operational execution, not an admitted Oracle
condition. The shared-history proof must later justify all of these reads
on one and the same CandidateConstraints witness. -/
def consumerOracle (map : TensorMap2D) (first second : BitVec 64) : Oracle := fun q=>
  if q=0 then .tensorMap2D map
  else if q=1 then .bytes 8 (integerBytes 8 first)
  else if q=2 then .bytes 8 (integerBytes 8 second)
  else if q=3 then .scalar (.predicate true)
  else if q=4 then .scalar (.bits 64 first)
  else .scalar (.bits 64 second)

end PTX.Model.Tests.TensorMapHistory
