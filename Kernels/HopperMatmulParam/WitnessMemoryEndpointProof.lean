import Kernels.HopperMatmulParam.WitnessMemoryRelations
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_memory_rf_endpoints
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).rfEndpoints := by
  intro byte source read edge
  change matrixRF p profile initial a b pre byte source read at edge
  refine ⟨?_,?_⟩
  · change (matrixMemoryGraph p profile initial a b pre).toByteGraph.readsByte read byte
    exact edge.2
  · change (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte source
    rw [edge.1]
    exact matrix_selected_source_exists p profile initial a b pre byte read

#print axioms matrix_memory_rf_endpoints

theorem matrix_memory_co_endpoints
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).coEndpoints := by
  intro byte source target edge
  change matrixCO p profile initial a b pre byte source target at edge
  refine ⟨?_,?_⟩
  · change (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte source
    exact edge.1
  · change (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte target
    exact edge.2.1

#print axioms matrix_memory_co_endpoints

theorem matrix_memory_read_source_law
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).toByteGraph.ReadSourceLaw
      ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po
      ((matrixMemoryWitness p profile initial a b pre).cause (matrixObserved p profile initial a b pre)) := by
  intro read byte reads untainted
  refine ⟨matrixSelectedSource p profile initial a b pre byte read,?_,?_,?_⟩
  · change (matrixMemoryGraph p profile initial a b pre).toByteGraph.sourceExists byte _
    exact matrix_selected_source_exists p profile initial a b pre byte read
  · change matrixRF p profile initial a b pre byte _ read
    exact ⟨rfl,reads⟩
  · intro other edge
    change matrixRF p profile initial a b pre byte other read at edge
    exact edge.1

#print axioms matrix_memory_read_source_law
end HopperMatmulParam.Witness
