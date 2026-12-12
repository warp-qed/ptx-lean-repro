import Kernels.AmpereTiledMatmul.NativeCopySourceReadFrameProof
import Kernels.AmpereTiledMatmul.CopyValueTransportProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Common positive-byte transport connects a real source-read event to its
real shared write. Old-layout copy evidence is supplied by the proved actual
source correspondence; the observed prefix and graph remain the enlarged ones. -/
theorem a_copy_values_from_actual_prefix (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (sliceBefore : slice<p.k.toNat/16) (s : MachineState)
    (read write : MemoryAccess SymbolicByte) (query instruction : Nat)
    (data : s.CpAsyncDataEvidence (geometry p) thread (memory p) (e.execution.oracle thread)
      copyAInstruction (pointerAt (aCopySource p thread p.n p.k p.a) slice)
      ((sharedACopy p thread).setWidth 64) 16 (some read) write query)
    (prefixIndex : Nat) (state : MachineState) (before : prefixIndex≤e.execution.steps thread)
    (reached : runNative p profile thread larger (e.execution.oracle thread) prefixIndex=state)
    (members : ∀ event∈cpAsyncEvents ((geometry p).threadId thread) instruction (some read) write,event∈state.events) :
    ∃ (readSize : read.footprint.size=16) (writeSize : write.footprint.size=16),
      (∀ i : Fin read.footprint.size,read.payload i=initial ⟨0,aCopyByteOffset p thread slice (i.cast readSize)⟩) ∧
      (∀ i : Fin write.footprint.size,write.payload i=initial ⟨0,aCopyByteOffset p thread slice (i.cast writeSize)⟩) := by
  obtain ⟨payload,actualRead,payloadSize,readEq,_,madeRead,_⟩:=
    a_copy_read_allocation p initial a b pre thread active slice sliceBefore s
      (e.execution.oracle thread) (some read) write query data
  have sameRead : actualRead=read:=(Option.some.inj readEq).symm
  subst actualRead
  obtain ⟨readId,_,readMemory⟩:=observed_copy_source_read p profile initial larger e w
    (extended_kernel_admitted p profile initial a b pre larger extension) thread
    prefixIndex state before reached instruction read write members
  obtain ⟨readSize,readValues⟩:=actual_a_copy_read_values p profile initial a b pre larger extension e complete w constraints
    thread active slice sliceBefore payload payloadSize read madeRead readId _ readMemory rfl
  obtain ⟨transportRead,transportEq,transportSize,writeSize,transport,_⟩:=
    MachineState.CpAsyncDataEvidence.positive_byte_transport s (geometry p) thread (memory p)
      (e.execution.oracle thread) copyAInstruction _ _ 16 (by decide) (some read) write query data
  have sameTransport : transportRead=read:=(Option.some.inj transportEq).symm
  subst transportRead
  change write.footprint.size=16 at writeSize
  refine ⟨readSize,writeSize,readValues,?_⟩
  intro i
  obtain ⟨j,index,byteValue⟩:=transport i (by have bound:=i.isLt;omega)
  have indices : j.cast readSize=i.cast writeSize:=Fin.ext index
  calc
    write.payload i=read.payload j:=byteValue
    _=initial ⟨0,aCopyByteOffset p thread slice (j.cast readSize)⟩:=readValues j
    _=initial ⟨0,aCopyByteOffset p thread slice (i.cast writeSize)⟩:=by rw [indices]

#print axioms a_copy_values_from_actual_prefix

/-- Use the actual source-read event and the existing common positive-byte
transport theorem to identify every byte of this full source copy. -/
theorem b_copy_values_from_actual_prefix (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (sliceBefore : slice<p.k.toNat/16) (s : MachineState)
    (read write : MemoryAccess SymbolicByte) (query instruction : Nat)
    (data : s.CpAsyncDataEvidence (geometry p) thread (memory p) (e.execution.oracle thread)
      copyBInstruction (pointerAt (bCopySource p thread p.n p.k p.b) slice)
      ((sharedBCopy p thread).setWidth 64) 8 (some read) write query)
    (prefixIndex : Nat) (state : MachineState) (before : prefixIndex≤e.execution.steps thread)
    (reached : runNative p profile thread larger (e.execution.oracle thread) prefixIndex=state)
    (members : ∀ event∈cpAsyncEvents ((geometry p).threadId thread) instruction (some read) write,event∈state.events) :
    ∃ (readSize : read.footprint.size=8) (writeSize : write.footprint.size=8),
      (∀ i : Fin read.footprint.size,read.payload i=initial ⟨1,bCopyByteOffset p thread slice (i.cast readSize)⟩) ∧
      (∀ i : Fin write.footprint.size,write.payload i=initial ⟨1,bCopyByteOffset p thread slice (i.cast writeSize)⟩) := by
  obtain ⟨payload,actualRead,payloadSize,readEq,_,madeRead,_⟩:=
    b_copy_read_allocation p initial a b pre thread active slice sliceBefore s
      (e.execution.oracle thread) (some read) write query data
  have sameRead : actualRead=read:=(Option.some.inj readEq).symm
  subst actualRead
  obtain ⟨readId,_,readMemory⟩:=observed_copy_source_read p profile initial larger e w
    (extended_kernel_admitted p profile initial a b pre larger extension) thread
    prefixIndex state before reached instruction read write members
  obtain ⟨readSize,readValues⟩:=actual_b_copy_read_values p profile initial a b pre larger extension e complete w constraints
    thread active slice sliceBefore payload payloadSize read madeRead readId _ readMemory rfl
  obtain ⟨transportRead,transportEq,transportSize,writeSize,transport,_⟩:=
    MachineState.CpAsyncDataEvidence.positive_byte_transport s (geometry p) thread (memory p)
      (e.execution.oracle thread) copyBInstruction _ _ 8 (by decide) (some read) write query data
  have sameTransport : transportRead=read:=(Option.some.inj transportEq).symm
  subst transportRead
  change write.footprint.size=8 at writeSize
  refine ⟨readSize,writeSize,readValues,?_⟩
  intro i
  obtain ⟨j,index,byteValue⟩:=transport i (by have bound:=i.isLt;omega)
  have indices : j.cast readSize=i.cast writeSize:=Fin.ext index
  calc
    write.payload i=read.payload j:=byteValue
    _=initial ⟨1,bCopyByteOffset p thread slice (j.cast readSize)⟩:=readValues j
    _=initial ⟨1,bCopyByteOffset p thread slice (i.cast writeSize)⟩:=by rw [indices]

#print axioms b_copy_values_from_actual_prefix

end AmpereTiledMatmul.NativeFrame
