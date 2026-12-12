import Kernels.AmpereTiledMatmul.NativeSliceCopyWriteValueFrameProof
import Kernels.AmpereTiledMatmul.NativeSliceCopyClassesFrameProof
import Kernels.AmpereTiledMatmul.ClassifiedCopyValueProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every actual classified copy receives the real input matrix bytes through
actual prefix reads,byte transport and the original async-origin uniqueness rule. -/
theorem classified_a_copy_write_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).event? id=some event)
    (classified : SharedCopyWriteAt p thread false (78+15*slice) event access) :
    ∃ size : access.footprint.size=16,∀ i : Fin access.footprint.size,
      access.payload i=initial ⟨0,aCopyByteOffset p thread slice (i.cast size)⟩ := by
  obtain ⟨writeA,writeB,sizeA,sizeB,effectA,effectB,actualA,actualB,valuesA,valuesB⟩:=
    actual_slice_copy_write_values p profile initial a b pre larger extension e complete w constraints
      thread active slice before
  have sameId : id=effectA:=(w.graph e).async_origin_identity_is_unique constraints.asyncSlots
    id effectA event _ ((geometry p).threadId thread) (78+15*slice) 0 1 actual actualA classified.1 rfl
  have known:=classified_copy_memory p (w.graph e) thread false (78+15*slice) id event access actual classified
  have other : (w.graph e).memory? effectA=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some writeA⟩:=by
    simp [ExecutionGraph.memory?,actualA,Event.memory?]
  rw [sameId] at known
  have accessEq : access=writeA:=
    Option.some.inj (congrArg MemoryOperation.write (Option.some.inj (known.symm.trans other)))
  subst access
  exact ⟨sizeA,valuesA⟩

theorem classified_a_copy_matrix_bytes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).event? id=some event)
    (classified : SharedCopyWriteAt p thread false (78+15*slice) event access) :
    ∃ size : access.footprint.size=16,∀ i : Fin access.footprint.size,
      access.payload i=matrixByte .f16 false p.m.toNat p.k.toNat a
        ⟨aCopyByteOffset p thread slice (i.cast size),
          a_copy_byte_offset_bound p initial a b pre thread active slice before (i.cast size)⟩ := by
  obtain ⟨size,values⟩:=classified_a_copy_write_values p profile initial a b pre larger extension e complete w constraints
    thread active slice before id event access actual classified
  refine ⟨size,?_⟩
  intro i
  exact (values i).trans (pre.inputA ⟨aCopyByteOffset p thread slice (i.cast size),
    a_copy_byte_offset_bound p initial a b pre thread active slice before (i.cast size)⟩)

#print axioms classified_a_copy_matrix_bytes

/-- Transfer the value fact to ANY actual copy ID with this dynamic origin,
using the unchanged uniqueness rule for asynchronous event identities. -/
theorem classified_b_copy_write_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).event? id=some event)
    (classified : SharedCopyWriteAt p thread true (79+15*slice) event access) :
    ∃ size : access.footprint.size=8,∀ i : Fin access.footprint.size,
      access.payload i=initial ⟨1,bCopyByteOffset p thread slice (i.cast size)⟩ := by
  obtain ⟨writeA,writeB,sizeA,sizeB,effectA,effectB,actualA,actualB,valuesA,valuesB⟩:=
    actual_slice_copy_write_values p profile initial a b pre larger extension e complete w constraints
      thread active slice before
  have sameId : id=effectB:=(w.graph e).async_origin_identity_is_unique constraints.asyncSlots
    id effectB event _ ((geometry p).threadId thread) (79+15*slice) 0 1 actual actualB classified.1 rfl
  have known:=classified_copy_memory p (w.graph e) thread true (79+15*slice) id event access actual classified
  have other : (w.graph e).memory? effectB=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some writeB⟩:=by
    simp [ExecutionGraph.memory?,actualB,Event.memory?]
  rw [sameId] at known
  have accessEq : access=writeB:=
    Option.some.inj (congrArg MemoryOperation.write (Option.some.inj (known.symm.trans other)))
  subst access
  exact ⟨sizeB,valuesB⟩

theorem classified_b_copy_matrix_bytes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).event? id=some event)
    (classified : SharedCopyWriteAt p thread true (79+15*slice) event access) :
    ∃ size : access.footprint.size=8,∀ i : Fin access.footprint.size,
      access.payload i=matrixByte .f16 true p.k.toNat p.n.toNat b
        ⟨bCopyByteOffset p thread slice (i.cast size),
          b_copy_byte_offset_bound p initial a b pre thread active slice before (i.cast size)⟩ := by
  obtain ⟨size,values⟩:=classified_b_copy_write_values p profile initial a b pre larger extension e complete w constraints
    thread active slice before id event access actual classified
  refine ⟨size,?_⟩
  intro i
  exact (values i).trans (pre.inputB ⟨bCopyByteOffset p thread slice (i.cast size),
    b_copy_byte_offset_bound p initial a b pre thread active slice before (i.cast size)⟩)

#print axioms classified_b_copy_matrix_bytes

#print axioms classified_a_copy_matrix_bytes
#print axioms classified_b_copy_matrix_bytes
end AmpereTiledMatmul.NativeFrame
