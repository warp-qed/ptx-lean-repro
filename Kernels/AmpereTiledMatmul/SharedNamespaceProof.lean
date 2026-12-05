import Kernels.AmpereTiledMatmul.ComponentCopyCoverProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem shared_layout_namespace (p : Params) (cta : CTAId) (address : ByteAddress)
    (byte : PhysicalByte) (space : address.space=.shared cta)
    (mapped : (memory p).layout address=some byte) :
    byte.allocation=4+cta.block ∧
      cta.cluster.device=p.launch.device ∧ cta.cluster.grid=p.launch.grid ∧
      cta.cluster.cluster=cta.block := by
  simp only [memory,space] at mapped
  split at mapped
  · rename_i valid
    cases mapped
    exact ⟨rfl,valid.1,valid.2.1,valid.2.2.1⟩
  · cases mapped

/-- Even across candidate CTA names, the actual layout does not alias two
shared namespaces. This follows from checked owner fields and allocation
numbers; it is not a new global anti-aliasing assumption. -/
theorem shared_physical_namespace_unique (p : Params)
    (firstCTA secondCTA : CTAId) (first second : ByteAddress) (byte : PhysicalByte)
    (firstSpace : first.space=.shared firstCTA) (secondSpace : second.space=.shared secondCTA)
    (firstMapped : (memory p).layout first=some byte)
    (secondMapped : (memory p).layout second=some byte) : firstCTA=secondCTA := by
  have firstMeta:=shared_layout_namespace p firstCTA first byte firstSpace firstMapped
  have secondMeta:=shared_layout_namespace p secondCTA second byte secondSpace secondMapped
  have blocks : firstCTA.block=secondCTA.block:=by omega
  rcases firstCTA with ⟨⟨firstDevice,firstGrid,firstCluster⟩,firstBlock⟩
  rcases secondCTA with ⟨⟨secondDevice,secondGrid,secondCluster⟩,secondBlock⟩
  simp only at firstMeta secondMeta blocks
  have devices : firstDevice=secondDevice:=firstMeta.2.1.trans secondMeta.2.1.symm
  have grids : firstGrid=secondGrid:=firstMeta.2.2.1.trans secondMeta.2.2.1.symm
  have clusters : firstCluster=secondCluster:=firstMeta.2.2.2.trans (blocks.trans secondMeta.2.2.2.symm)
  cases devices;cases grids;cases clusters;cases blocks
  rfl

theorem shared_access_physical_namespace_unique (p : Params)
    (first second : MemoryAccess SymbolicByte) (firstCTA secondCTA : CTAId)
    (byte : PhysicalByte) (firstValue secondValue : SymbolicByte)
    (firstSpace : first.footprint.space=.shared firstCTA)
    (secondSpace : second.footprint.space=.shared secondCTA)
    (firstPhysical : first.atPhysical (memory p).layout byte firstValue)
    (secondPhysical : second.atPhysical (memory p).layout byte secondValue) : firstCTA=secondCTA := by
  obtain ⟨i,firstMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp firstPhysical
  obtain ⟨j,secondMapped,_⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp secondPhysical
  exact shared_physical_namespace_unique p firstCTA secondCTA
    (first.footprint.byteAt i) (second.footprint.byteAt j) byte firstSpace secondSpace firstMapped secondMapped

#print axioms shared_access_physical_namespace_unique
end AmpereTiledMatmul.Verification
