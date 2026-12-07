import Kernels.HopperMatmulParam.WitnessMemoryCausalLawsProof
import Kernels.HopperMatmulParam.SourceRefillAccessConstructorProof
import Kernels.HopperMatmulParam.SourceRefillByteWitnessProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Proof evidence only: source protocols and two already-derived memory
properties. This is not an admission predicate or a substitute Consistent. -/
structure SourceCausalProofFacts {launch : KernelLaunch}
    (e : ObservedExecution launch) (w : ConsistencyWitness) extends CausalityProtocolEvidence e w : Prop where
  coherenceStructure : (w.graph e).toByteGraph.CoherenceStructure
  coherence : (w.graph e).toByteGraph.CoherenceAxiom (w.cause e)

theorem matrix_source_causal_proof_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    SourceCausalProofFacts (Witness.matrixObserved p profile initial a b pre)
      (Witness.matrixMemoryWitness p profile initial a b pre) := by
  exact {
    toCausalityProtocolEvidence := Witness.matrix_joint_causal_protocols p profile initial a b pre
      (Witness.matrixRF p profile initial a b pre) (Witness.matrixCO p profile initial a b pre)
    coherenceStructure := Witness.matrix_memory_coherence_structure p profile initial a b pre
    coherence := Witness.matrix_memory_coherence p profile initial a b pre }

#print axioms matrix_source_causal_proof_facts
end HopperMatmulParam
