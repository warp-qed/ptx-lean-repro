import Kernels.HopperMatmulParam.WitnessMatrixInitialOrSharedProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Source execution and the real observer graph both agree with initial
bytes outside output/shared storage. No global ValueAgreement premise. -/
theorem matrix_graph_read_initial
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (w.graph (matrixObserved p profile initial a b pre)).toByteGraph.reads read byte value)
    (notOutput : byte.allocation≠2) (notShared : byte.allocation≠6) :
    initial byte=value := by
  let e := matrixObserved p profile initial a b pre
  obtain ⟨operation,found,access,selected,physical⟩ := reading
  change (w.graph e).memory? read=some operation at found
  rcases graph_memory_cases p profile initial e w read operation found with
    ⟨thread,event,member,here,memoryHere⟩ | ⟨site,inDomain,rfl,here⟩
  · have actual := matrix_execution_initial_or_shared p profile initial a b pre thread
      event operation access member memoryHere selected byte value physical
    rcases actual with initialValue | shared
    · exact initialValue
    · exact False.elim (notShared shared)
  · have accessEq : (⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩ :
        MemoryAccess SymbolicByte)=access := Option.some.inj selected
    subst access
    have same := observer_access_physical_unique (memory p initial).layout site
      (e.observed site.physical) byte value (e.domain.resolved site inDomain) physical
    rcases same with ⟨rfl,rfl⟩
    change initial site.physical =
      (if output : site.physical.allocation=2 ∧ site.physical.offset < 2048 then
        matrixByte .f32 false 64 8 (product p a b) ⟨site.physical.offset,output.2⟩ else initial site.physical)
    simp only [notOutput,false_and,↓reduceDIte]

/-- Actual input-only ValueAgreement. The complete ValueAgreement obligation
for shared reads and final C observations remains separate and explicit. -/
theorem matrix_memory_input_value
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (read : Nat) (byte : PhysicalByte) (source : WriteSource) (value : SymbolicByte)
    (reading : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.reads read byte value)
    (notOutput : byte.allocation≠2) (notShared : byte.allocation≠6)
    (readsFrom : matrixRF p profile initial a b pre byte source read) :
    ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.sourceValue byte source value := by
  have initialValue := matrix_graph_read_initial p profile initial a b pre
    (matrixMemoryWitness p profile initial a b pre) read byte value reading notOutput notShared
  have absent := input_unwritten_of_original_pre p profile initial a b pre
    (matrixObserved p profile initial a b pre) (kernel_admitted p profile initial)
    (matrix_observed_complete p profile initial a b pre) (matrixMemoryWitness p profile initial a b pre)
    byte notOutput notShared
  have sourceEq := matrix_memory_initial_source_of_no_writers p profile initial a b pre byte read source absent readsFrom
  rw [sourceEq]
  exact initialValue

#print axioms matrix_graph_read_initial
#print axioms matrix_memory_input_value
end HopperMatmulParam.Witness
