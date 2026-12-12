import Kernels.AmpereTiledMatmul.NativeWitnessObserverRankFrameProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every actual completion Observer read agrees with its selected source,
for the constructed enlarged candidate. Physical identity comes from the
FULL domain's actual mapping, including global views of shared backing. -/
theorem ranked_observer_read_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (read : Nat) (site : GlobalObservationSite) (member : site∈domain.sites)
    (reader : (rankedGraph p (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger))).event? read=
      some (observerEvent p.launch site (finalByte p profile initial a b pre larger site.physical)))
    (byte : PhysicalByte) (value : SymbolicByte) (source : WriteSource)
    (physical : (MemoryAccess.mk (singletonFootprint site.address)
      (fun _=>finalByte p profile initial a b pre larger site.physical)).atPhysical larger.layout byte value)
    (selected : (rankedGraph p (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger))).rf byte source read) :
    (rankedGraph p (observed p profile initial a b pre larger domain (finalByte p profile initial a b pre larger))).toByteGraph.sourceValue
      byte source value := by
  obtain ⟨sameByte,sameValue⟩:=observer_access_physical_unique larger.layout site
    (finalByte p profile initial a b pre larger site.physical) byte value (domain.resolved site member) physical
  subst byte
  subst value
  exact actual_ranked_observer_source_value p profile initial a b pre larger extension domain read site reader site.physical source selected

#print axioms ranked_observer_read_value
end AmpereTiledMatmul.NativeWitness
