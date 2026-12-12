import Kernels.AmpereTiledMatmul.NativeWitnessProtocolProjectionFrameProof
import Common.Proof.Execution.Collectives.MatrixProtocolLookupRules

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop) (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (sc : Rel Nat)
include extension

theorem program_order_eq :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).po=
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).po := by
  funext first second
  unfold ExecutionGraph.po ExecutionGraph.programPoint ExecutionGraph.event? ObservedExecution.toGraph
  rw [program_point_lookup_eq p profile initial a b pre larger extension domain bytes first,
    program_point_lookup_eq p profile initial a b pre larger extension domain bytes second]

theorem mma_lookup_eq :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).mma16816?=
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).mma16816? := by
  funext id
  rw [ExecutionGraph.mma_lookup_as_bind,ExecutionGraph.mma_lookup_as_bind]
  exact projected_lookup_eq p profile initial a b pre larger extension domain bytes ExecutionGraph.mmaEventRecord?
    (by intro launch site value;rfl) id

theorem ld_matrix_lookup_eq :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).ldMatrix?=
      ((Witness.observed p profile initial a b pre).toGraph rf co sc).ldMatrix? := by
  funext id
  rw [ExecutionGraph.ld_matrix_lookup_as_bind,ExecutionGraph.ld_matrix_lookup_as_bind]
  exact projected_lookup_eq p profile initial a b pre larger extension domain bytes ExecutionGraph.ldMatrixEventRecord?
    (by intro launch site value;rfl) id

theorem actual_mma_protocol :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).Mma16816Protocol (geometry p)
      (sourceMmaMatching (observed p profile initial a b pre larger domain bytes)) := by
  rw [source_mma_matching_eq p profile initial a b pre larger extension domain bytes]
  exact ExecutionGraph.mma_protocol_of_lookup_eq _ _ (geometry p) _
    (mma_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc)
    (program_order_eq p profile initial a b pre larger extension domain bytes rf co sc)
    (Witness.observed_mma_protocol p profile initial a b pre rf co sc)

theorem actual_ld_matrix_protocol :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).LdMatrixProtocol (geometry p)
      (sourceLdMatching (observed p profile initial a b pre larger domain bytes)) := by
  rw [source_ld_matching_eq p profile initial a b pre larger extension domain bytes]
  exact ExecutionGraph.ld_matrix_protocol_of_lookup_eq _ _ (geometry p) _
    (ld_matrix_lookup_eq p profile initial a b pre larger extension domain bytes rf co sc)
    (program_order_eq p profile initial a b pre larger extension domain bytes rf co sc)
    (Witness.observed_ld_protocol p profile initial a b pre rf co sc)

end
#print axioms program_order_eq
#print axioms actual_mma_protocol
#print axioms actual_ld_matrix_protocol
end AmpereTiledMatmul.NativeWitness
