import Kernels.HopperMatmulParam.InputMatrixByteProof
import Kernels.HopperMatmulParam.InputReadValueProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem matrix_cell_bound (rows cols : Nat) (row : Fin rows) (column : Fin cols) :
    row.val*cols+column.val<rows*cols := by
  have multiplied : (row.val+1)*cols≤rows*cols:=Nat.mul_le_mul_right cols (by omega)
  simp only [Nat.add_mul,one_mul] at multiplied
  omega

theorem actual_a_source_element_bytes_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (row : Fin 64) (k : Fin (inner p))
    (payload : EncodedScalar) (two : payload.size=2) (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 (p.a.toNat+2*(row.val*inner p+k.val))) payload payload.size=.ok access)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (read : operation.read=some access) :
    ∃ size : access.footprint.size=2,
      ∀ i : Fin access.footprint.size,access.payload i=realBytes .f16 (a row k) (i.cast size) := by
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,rest⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread) .global _ _ payload.size access made
  have size : access.footprint.size=2:=sizeEq.trans two
  have cellBound:=matrix_cell_bound 64 (inner p) row k
  have span : 2*(row.val*inner p+k.val)+payload.size≤p.byteLength .a:=by
    change 2*(row.val*inner p+k.val)+payload.size≤2*(64*inner p)
    rw [two]
    omega
  refine ⟨size,?_⟩
  intro i
  have bytes:=source_read_bytes_of_enabled_laws p profile initial a b pre e admission complete w laws thread
    .a (2*(row.val*inner p+k.val)) payload access span made (by decide) (by decide) id operation found read i
  exact bytes.trans (pre_input_a_element_byte p initial a b pre row k (i.cast size))

theorem actual_b_source_element_bytes_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (k : Fin (inner p)) (column : Fin 8)
    (payload : EncodedScalar) (two : payload.size=2) (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 (p.b.toNat+2*(column.val*inner p+k.val))) payload payload.size=.ok access)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (read : operation.read=some access) :
    ∃ size : access.footprint.size=2,
      ∀ i : Fin access.footprint.size,access.payload i=realBytes .f16 (b k column) (i.cast size) := by
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,rest⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread) .global _ _ payload.size access made
  have size : access.footprint.size=2:=sizeEq.trans two
  have cellBound:=matrix_cell_bound 8 (inner p) column k
  have span : 2*(column.val*inner p+k.val)+payload.size≤p.byteLength .b:=by
    change 2*(column.val*inner p+k.val)+payload.size≤2*(inner p*8)
    rw [two]
    have swapped : 8*inner p=inner p*8:=Nat.mul_comm _ _
    rw [swapped] at cellBound
    omega
  refine ⟨size,?_⟩
  intro i
  have bytes:=source_read_bytes_of_enabled_laws p profile initial a b pre e admission complete w laws thread
    .b (2*(column.val*inner p+k.val)) payload access span made (by decide) (by decide) id operation found read i
  exact bytes.trans (pre_input_b_element_byte p initial a b pre k column (i.cast size))

#print axioms matrix_cell_bound
#print axioms actual_a_source_element_bytes_of_enabled_laws
#print axioms actual_b_source_element_bytes_of_enabled_laws
end HopperMatmulParam
