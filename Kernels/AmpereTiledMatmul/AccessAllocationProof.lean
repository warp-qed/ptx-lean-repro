import Common.Proof.Execution.Collectives.CpAsyncOrdinaryDataRules
import Kernels.AmpereTiledMatmul.CopySourceLayoutProof
import Common.Proof.Execution.Memory.MemoryAccessRules

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Recover physical byte identities and actual payloads from the successful
unified global access constructor and the original launch layout. -/
theorem global_access_physical_bytes (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar) (alignment allocation : Nat)
    (offset : Fin payload.size → Nat) (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
      .global raw payload alignment=.ok access)
    (layout : ∀ i : Fin payload.size,(memory p).layout
      ⟨.global p.launch.device,raw+BitVec.ofNat 64 i.val⟩=some ⟨allocation,offset i⟩) :
    ∀ physical value,access.atPhysical (memory p).layout physical value →
      ∃ i : Fin payload.size,physical=⟨allocation,offset i⟩ ∧ value=payload.bytes i := by
  obtain ⟨address,resolved,space,base,size,bytes,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread)
      .global raw payload alignment access made
  have expectedResolve : (memory p).addressing.resolve ((geometry p).threadId thread) .global raw=
      some ⟨.global p.launch.device,raw⟩:=by
    change some (⟨.global p.launch.device,BitVec.ofNat 64 (raw.toNat%2^64)⟩ : ByteAddress)=_
    rw [Nat.mod_eq_of_lt raw.isLt]
    simp [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have addressEq:=Option.some.inj (resolved.symm.trans expectedResolve)
  subst address
  intro physical value actual
  obtain ⟨i,physicalByte,actualValue⟩:=(MemoryAccess.atPhysical_iff_index access (memory p).layout physical value).mp actual
  let j : Fin payload.size:=i.cast size
  have location : access.footprint.byteAt i=⟨.global p.launch.device,raw+BitVec.ofNat 64 i.val⟩:=by
    dsimp only [Footprint.byteAt]
    rw [space,base,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have known : (memory p).layout (access.footprint.byteAt i)=some ⟨allocation,offset j⟩:=by
    rw [location]
    exact layout j
  have physicalEq : physical=⟨allocation,offset j⟩:=Option.some.inj (physicalByte.symm.trans known)
  have valueEq : value=payload.bytes j:=
    actualValue.symm.trans (MemoryAccess.payload_apply_of_heq access payload.bytes size bytes i)
  exact ⟨j,physicalEq,valueEq⟩

theorem a_copy_read_allocation (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat)
    (before : slice<p.k.toNat/16) (s : MachineState) (O : Oracle)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) (query : Nat)
    (data : s.CpAsyncDataEvidence (geometry p) thread (memory p) O copyAInstruction
      (pointerAt (aCopySource p thread p.n p.k p.a) slice)
      ((sharedACopy p thread).setWidth 64) 16 read write query) :
    ∃ (payload : EncodedScalar) (access : MemoryAccess SymbolicByte),
      payload.size=16 ∧ read=some access ∧ query=s.query+1 ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (pointerAt (aCopySource p thread p.n p.k p.a) slice) payload 16=.ok access ∧
      ∀ physical value,access.atPhysical (memory p).layout physical value → physical.allocation=0 := by
  obtain ⟨payload,access,size,_,_,made,readEq,queryEq,_⟩:=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source s (geometry p) thread (memory p) O
      copyAInstruction _ _ 16 (by decide) read write query data (by rfl)
  refine ⟨payload,access,size,readEq,queryEq,made,?_⟩
  intro physical value actual
  obtain ⟨i,physicalEq,_⟩:=global_access_physical_bytes p thread
    (pointerAt (aCopySource p thread p.n p.k p.a) slice) payload 16 0
    (fun i=>aCopyByteOffset p thread slice (i.cast size)) access made
    (by
      intro i
      exact a_copy_byte_layout p initial a b pre thread active slice before (i.cast size))
    physical value actual
  exact congrArg PhysicalByte.allocation physicalEq

theorem b_copy_read_allocation (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat)
    (before : slice<p.k.toNat/16) (s : MachineState) (O : Oracle)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) (query : Nat)
    (data : s.CpAsyncDataEvidence (geometry p) thread (memory p) O copyBInstruction
      (pointerAt (bCopySource p thread p.n p.k p.b) slice)
      ((sharedBCopy p thread).setWidth 64) 8 read write query) :
    ∃ (payload : EncodedScalar) (access : MemoryAccess SymbolicByte),
      payload.size=8 ∧ read=some access ∧ query=s.query+1 ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (pointerAt (bCopySource p thread p.n p.k p.b) slice) payload 8=.ok access ∧
      ∀ physical value,access.atPhysical (memory p).layout physical value → physical.allocation=1 := by
  obtain ⟨payload,access,size,_,_,made,readEq,queryEq,_⟩:=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source s (geometry p) thread (memory p) O
      copyBInstruction _ _ 8 (by decide) read write query data (by rfl)
  refine ⟨payload,access,size,readEq,queryEq,made,?_⟩
  intro physical value actual
  obtain ⟨i,physicalEq,_⟩:=global_access_physical_bytes p thread
    (pointerAt (bCopySource p thread p.n p.k p.b) slice) payload 8 1
    (fun i=>bCopyByteOffset p thread slice (i.cast size)) access made
    (by
      intro i
      exact b_copy_byte_layout p initial a b pre thread active slice before (i.cast size))
    physical value actual
  exact congrArg PhysicalByte.allocation physicalEq

theorem output_store_allocation (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (last : Fin 4 → ℝ) (i : Fin 4)
    (before next : MachineState) (data : OutputStoreData p thread last i before next) :
    ∃ access : MemoryAccess SymbolicByte,
      next=(before.emitMemory (geometry p) thread
        ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance ∧
      ∀ physical value,access.atPhysical (memory p).layout physical value → physical.allocation=2 := by
  obtain ⟨access,made,nextEq⟩:=data
  refine ⟨access,nextEq,?_⟩
  intro physical value actual
  obtain ⟨byte,physicalEq,_⟩:=global_access_physical_bytes p thread (outputStoreAddress p thread i)
    (outputStorePayload last i) 4 2 (fun byte=>4*outputElementIndex p thread i+byte.val) access made
    (by intro byte;exact output_store_byte_layout p initial a b pre thread active i byte)
    physical value actual
  exact congrArg PhysicalByte.allocation physicalEq

#print axioms global_access_physical_bytes
#print axioms a_copy_read_allocation
#print axioms b_copy_read_allocation
#print axioms output_store_allocation
end AmpereTiledMatmul.Verification
