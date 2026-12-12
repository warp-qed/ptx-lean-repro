import Kernels.AmpereTiledMatmul.NativeInputWriteExclusionFrameProof
import Kernels.AmpereTiledMatmul.CopySourceByteValueProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Actual input read bytes follow from the proved full-graph guard,
original memory laws and actual write exclusion. Ordinary reads remain
Oracle-driven; their values are conclusions, never added Pre conditions. -/
theorem source_read_byte_value (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).memory? id=some operation) (reading : operation.read=some access)
    (i : Fin access.footprint.size) (allocation offset : Nat) (input : allocation=0 ∨ allocation=1)
    (layout : (memory p).layout (access.footprint.byteAt i)=some ⟨allocation,offset⟩) :
    access.payload i=initial ⟨allocation,offset⟩ := by
  have laws:=original_pre_memory_laws p profile initial a b pre larger extension e complete w constraints
  have readByte : (w.graph e).toByteGraph.reads id ⟨allocation,offset⟩ (access.payload i):=
    ⟨operation,actual,access,reading,access.footprint.byteAt i,access.atAddress_byteAt i,extension.layout _ _ layout⟩
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨allocation,offset⟩ (access.payload i) readByte
    (input_untainted p profile initial a b pre larger extension e complete w constraints (w.cause e)
      allocation offset id input)
    (fun write written=>input_unwritten p profile initial a b pre larger extension e complete w constraints
      allocation offset write input written)


theorem actual_a_copy_read_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (payload : EncodedScalar) (payloadSize : payload.size=16)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (pointerAt (aCopySource p thread p.n p.k p.a) slice) payload 16=.ok access)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (actual : (w.graph e).memory? id=some operation) (reading : operation.read=some access) :
    ∃ size : access.footprint.size=16,∀ i : Fin access.footprint.size,
      access.payload i=initial ⟨0,aCopyByteOffset p thread slice (i.cast size)⟩ := by
  obtain ⟨madeSize,locations⟩:=global_access_byte_layout p thread _ payload 16 0
    (fun i=>aCopyByteOffset p thread slice (i.cast payloadSize)) access made
    (by intro i;exact a_copy_byte_layout p initial a b pre thread active slice before (i.cast payloadSize))
  have size : access.footprint.size=16:=madeSize.trans payloadSize
  refine ⟨size,?_⟩
  intro i
  have location:=locations i
  have indices : (i.cast madeSize).cast payloadSize=i.cast size:=Fin.ext rfl
  rw [indices] at location
  exact source_read_byte_value p profile initial a b pre larger extension e complete w constraints
    id operation access actual reading i 0 _ (Or.inl rfl) location

#print axioms actual_a_copy_read_values

theorem actual_b_copy_read_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (payload : EncodedScalar) (payloadSize : payload.size=8)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (pointerAt (bCopySource p thread p.n p.k p.b) slice) payload 8=.ok access)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (actual : (w.graph e).memory? id=some operation) (reading : operation.read=some access) :
    ∃ size : access.footprint.size=8,∀ i : Fin access.footprint.size,
      access.payload i=initial ⟨1,bCopyByteOffset p thread slice (i.cast size)⟩ := by
  obtain ⟨madeSize,locations⟩:=global_access_byte_layout p thread _ payload 8 1
    (fun i=>bCopyByteOffset p thread slice (i.cast payloadSize)) access made
    (by intro i;exact b_copy_byte_layout p initial a b pre thread active slice before (i.cast payloadSize))
  have size : access.footprint.size=8:=madeSize.trans payloadSize
  refine ⟨size,?_⟩
  intro i
  have location:=locations i
  have indices : (i.cast madeSize).cast payloadSize=i.cast size:=Fin.ext rfl
  rw [indices] at location
  exact source_read_byte_value p profile initial a b pre larger extension e complete w constraints
    id operation access actual reading i 1 _ (Or.inr rfl) location

#print axioms actual_b_copy_read_values

#print axioms source_read_byte_value
end AmpereTiledMatmul.NativeFrame
