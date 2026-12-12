import Kernels.AmpereTiledMatmul.NativeWitnessAssemblyFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The actual ranked witness already supplies all original non-memory
fields and rf/co endpoint typing. The original full memory-law record is
still an explicit proof obligation, not a stronger Kernel Pre. -/
theorem ranked_consistent_of_enabled (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) :
    let e:=observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger)
    (rankedGraph p e).toByteGraph.EnabledMemoryLaws (rankedGraph p e).po ((rankedWitness p e).cause e) → Consistent e := by
  dsimp only
  let e:=observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger)
  intro laws
  exact source_witness_consistent_of_enabled p profile initial a b pre larger extension domain
    (finalByte p profile initial a b pre larger) (rankedRf p e) (rankedCo p e)
    (ranked_rf_endpoints p e) (ranked_co_endpoints p e) laws

#print axioms ranked_consistent_of_enabled
end AmpereTiledMatmul.NativeWitness
