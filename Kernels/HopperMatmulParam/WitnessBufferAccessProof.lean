import Kernels.HopperMatmulParam.WitnessAccessProof
import Kernels.HopperMatmulParam.InputElementValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Constructor success for an original physical buffer interval. -/
theorem buffer_access_exists (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (ordinary : buffer≠.arguments) (offset : Nat)
    (payload : EncodedScalar) (span : offset+payload.size≤p.byteLength buffer)
    (aligned : ((p.pointer buffer).toNat+offset)%payload.size=0) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)) payload payload.size=.ok access := by
  have positive:=payload.positive
  have noWrap:=pre.noWrap buffer
  have rawBound : (p.pointer buffer).toNat+offset<2^64:=by omega
  have rawNat : (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)).toNat=
      (p.pointer buffer).toNat+offset:=Nat.mod_eq_of_lt rawBound
  obtain ⟨access,made,rest⟩:=global_access_exists p initial thread
    (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)) payload
    (buffer_input_span p initial a b pre thread buffer ordinary offset payload.size payload.positive span)
    (by rw [rawNat];exact aligned) (by rw [rawNat];omega) (by
      intro i
      have index:=i.isLt
      have inside : offset+i.val<p.byteLength buffer:=by omega
      have addressEq : BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)+BitVec.ofNat 64 i.val=
          BitVec.ofNat 64 ((p.pointer buffer).toNat+(offset+i.val)):=by
        simp only [BitVec.ofNat_add,BitVec.add_assoc]
      rw [addressEq,pre_buffer_byte_layout_nat p initial a b pre buffer (offset+i.val) inside]
      rfl)
  exact ⟨access,made⟩

theorem buffer_pointer_half_aligned (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (buffer : Buffer) : (p.pointer buffer).toNat%2=0 := by
  have aligned:=pre.aligned buffer
  cases buffer <;> simp only [Buffer.alignment] at aligned <;> omega

theorem a_source_access_exists (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (row : Fin 64) (k : Fin (inner p))
    (payload : EncodedScalar) (two : payload.size=2) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (BitVec.ofNat 64 (p.a.toNat+2*(row.val*inner p+k.val))) payload payload.size=.ok access := by
  have bound:=matrix_cell_bound 64 (inner p) row k
  apply buffer_access_exists p initial a b pre thread .a (by decide) (2*(row.val*inner p+k.val)) payload
  · change 2*(row.val*inner p+k.val)+payload.size≤2*(64*inner p)
    rw [two]
    omega
  · rw [two,Nat.add_mod,buffer_pointer_half_aligned p initial a b pre .a]
    simp

theorem b_source_access_exists (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (k : Fin (inner p)) (column : Fin 8)
    (payload : EncodedScalar) (two : payload.size=2) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (BitVec.ofNat 64 (p.b.toNat+2*(column.val*inner p+k.val))) payload payload.size=.ok access := by
  have bound:=matrix_cell_bound 8 (inner p) column k
  apply buffer_access_exists p initial a b pre thread .b (by decide) (2*(column.val*inner p+k.val)) payload
  · change 2*(column.val*inner p+k.val)+payload.size≤2*(inner p*8)
    rw [two]
    have comm : 8*inner p=inner p*8:=Nat.mul_comm _ _
    rw [comm] at bound
    omega
  · rw [two,Nat.add_mod,buffer_pointer_half_aligned p initial a b pre .b]
    simp

theorem a_shared_access_exists (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (element : Fin 1024) (payload : EncodedScalar) (two : payload.size=2) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .sharedCTA
        ((aMap p).sharedByte (descriptorDecodeBytes (aBufferStart stage)) element.val)
        payload payload.size=.ok access := by
  have bounds:=a_tma_shared_bounds p stage element
  obtain ⟨access,made,rest⟩:=shared_access_exists p initial thread _ payload
    (by rw [two];exact bounds.2.2) (by rw [two];have hs:=stage.isLt;omega)
  exact ⟨access,made⟩

theorem b_shared_access_exists (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (element : Fin 128) (payload : EncodedScalar) (two : payload.size=2) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .sharedCTA
        ((bMap p).sharedByte (descriptorDecodeBytes (bBufferStart stage)) element.val)
        payload payload.size=.ok access := by
  have bounds:=b_tma_shared_bounds p stage element
  obtain ⟨access,made,rest⟩:=shared_access_exists p initial thread _ payload
    (by rw [two];exact bounds.2.2) (by rw [two];have hs:=stage.isLt;omega)
  exact ⟨access,made⟩

#print axioms buffer_access_exists
#print axioms buffer_pointer_half_aligned
#print axioms a_source_access_exists
#print axioms b_source_access_exists
#print axioms a_shared_access_exists
#print axioms b_shared_access_exists
end HopperMatmulParam.Witness
