import Kernels.AmpereTiledMatmul.NoMixedProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Forward byte identity of the actual global access constructor. -/
theorem global_access_byte_layout (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar) (alignment allocation : Nat)
    (offset : Fin payload.size → Nat) (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
      .global raw payload alignment=.ok access)
    (layout : ∀ i : Fin payload.size,(memory p).layout
      ⟨.global p.launch.device,raw+BitVec.ofNat 64 i.val⟩=some ⟨allocation,offset i⟩) :
    ∃ size : access.footprint.size=payload.size,
      ∀ i : Fin access.footprint.size,(memory p).layout (access.footprint.byteAt i)=
        some ⟨allocation,offset (i.cast size)⟩ := by
  obtain ⟨address,resolved,space,base,size,_,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p) ((geometry p).threadId thread) .global raw payload alignment access made
  have expected : (memory p).addressing.resolve ((geometry p).threadId thread) .global raw=
      some ⟨.global p.launch.device,raw⟩:=by
    change some (⟨.global p.launch.device,BitVec.ofNat 64 (raw.toNat%2^64)⟩ : ByteAddress)=_
    rw [Nat.mod_eq_of_lt raw.isLt]
    simp [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have same:=Option.some.inj (resolved.symm.trans expected)
  subst address
  refine ⟨size,?_⟩
  intro i
  have location : access.footprint.byteAt i=⟨.global p.launch.device,raw+BitVec.ofNat 64 i.val⟩:=by
    dsimp only [Footprint.byteAt]
    rw [space,base,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [location]
  exact layout (i.cast size)

/-- Read values now follow from the PROVED whole-graph applicability guard,
actual physical read byte, and absence of actual writes to the input. -/
theorem source_read_byte_value (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).memory? id=some operation) (reading : operation.read=some access)
    (i : Fin access.footprint.size) (allocation offset : Nat) (input : allocation=0 ∨ allocation=1)
    (layout : (memory p).layout (access.footprint.byteAt i)=some ⟨allocation,offset⟩) :
    access.payload i=initial ⟨allocation,offset⟩ := by
  have laws:=consistent_original_pre_memory_laws p profile initial a b pre e consistent complete w constraints
  have readByte : (w.graph e).toByteGraph.reads id ⟨allocation,offset⟩ (access.payload i):=
    ⟨operation,actual,access,reading,access.footprint.byteAt i,access.atAddress_byteAt i,layout⟩
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨allocation,offset⟩ (access.payload i) readByte
    (consistent_input_untainted p profile initial a b pre e consistent complete w.rf w.co w.sc (w.cause e)
      allocation offset id input)
    (fun write written=>consistent_input_unwritten p profile initial a b pre e consistent complete w.rf w.co w.sc
      allocation offset write input written)


theorem actual_a_copy_read_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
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
  exact source_read_byte_value p profile initial a b pre e consistent complete w constraints
    id operation access actual reading i 0 _ (Or.inl rfl) location

#print axioms actual_a_copy_read_values

theorem actual_b_copy_read_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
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
  exact source_read_byte_value p profile initial a b pre e consistent complete w constraints
    id operation access actual reading i 1 _ (Or.inr rfl) location

#print axioms actual_b_copy_read_values

end AmpereTiledMatmul.Verification
