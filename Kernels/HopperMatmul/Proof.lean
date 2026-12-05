import Kernels.HopperMatmul.WitnessExecutionProof
import Kernels.HopperMatmul.WitnessOutputProof
import Kernels.HopperMatmul.WitnessSourceLoopProof
import Kernels.HopperMatmul.WitnessLoopInitializationProof
import Kernels.HopperMatmul.WitnessLoopProof
import Kernels.HopperMatmul.WitnessLoopOracleProof
import Kernels.HopperMatmul.WitnessIterationProof
import Kernels.HopperMatmul.WitnessComputeTraceProof
import Kernels.HopperMatmul.WitnessRefillIterationProof
import Kernels.HopperMatmul.WitnessRefillPairProof
import Kernels.HopperMatmul.WitnessRefillOracleProof
import Kernels.HopperMatmul.WitnessRefillTransferProof
import Kernels.HopperMatmul.WitnessComputeFrameProof
import Kernels.HopperMatmul.WitnessFirstComputeProof
import Kernels.HopperMatmul.WitnessComputeRunProof
import Kernels.HopperMatmul.WitnessComputeOracleProof
import Kernels.HopperMatmul.WitnessWgmmaIssueProof
import Kernels.HopperMatmul.WitnessWgmmaReadProof
import Kernels.HopperMatmul.WitnessLoopEntryProof
import Kernels.HopperMatmul.WitnessPrefillConstructionProof
import Kernels.HopperMatmul.WitnessPrefillRunProof
import Kernels.HopperMatmul.WitnessPrefillOracleProof
import Kernels.HopperMatmul.WitnessInitialTmaProof
import Kernels.HopperMatmul.WitnessTmaCallProof
import Kernels.HopperMatmul.TmaCompletionHistoryProof
import Kernels.HopperMatmul.AllSourceMatrixDataProof
import Kernels.HopperMatmul.AllSourceMapValueProof
import Kernels.HopperMatmul.PrefillMapValueProof
import Kernels.HopperMatmul.RefillMapValueProof
import Kernels.HopperMatmul.Kernel
import Kernels.HopperMatmul.BarrierProducerProof
import Kernels.HopperMatmul.BarrierLifetimeProof
import Kernels.HopperMatmul.BarrierHistoryCountProof
import Kernels.HopperMatmul.WgmmaDotUpdateProof
import Kernels.HopperMatmul.ComputeAcquirePhaseProof
import Kernels.HopperMatmul.PreSatisfiabilityProof
import Kernels.HopperMatmul.SourceArrivalGraphProof
import Kernels.HopperMatmul.ProducerGenerationPhaseProof
import Kernels.HopperMatmul.CollectiveSourceOrderProof
import Kernels.HopperMatmul.CollectiveSourceCounterProof
import Kernels.HopperMatmul.BarrierWaitOrderProof
import Kernels.HopperMatmul.CtaSourceSynchronizationProof
import Kernels.HopperMatmul.SourceWaitPhaseUniquenessProof
import Kernels.HopperMatmul.OriginalPreWaitPhaseProof
import Kernels.HopperMatmul.TmaCompletionScopeProof

/- Checked partial proof entry. Original matrix Post and joint nonvacuity remain incomplete. -/
namespace HopperMatmul
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem source_decoded :
    Source.decodeFlatEntryBody Kernels.HopperMatmul.Source.sourceFunction0 parameterSymbols =
      .ok program := rfl
theorem source_instruction_count : program.length=68 := rfl
theorem parameter_layout :
    (do
      let declarations←Source.parameterDeclarations Kernels.HopperMatmul.Source.sourceFunction0.header
      let layout←Source.canonicalParameterLayout declarations .b64
      pure (layout.explicitParamSymbols .b64) : Source.M (List Source.AddressSymbol))=
      .ok parameterSymbols := rfl
theorem source_admitted : checkFoundationProgram program = .ok () := by decide
#print axioms source_decoded
#print axioms source_admitted
end HopperMatmul
