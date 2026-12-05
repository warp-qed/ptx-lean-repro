import Kernels.HopperMatmul.DescriptorBootstrapConflictProof
import Common.PTX.AsyncWeakMemoryRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem AccessPair.write_no_observation {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    ∀ other,¬g.toByteGraph.Observation g.po pair.writeId other:=
  g.async_weak_no_observation _ _ _ _ _ pair.writeOperation pair.writeHere rfl

theorem AccessPair.read_no_observation {g : ExecutionGraph SymbolicByte} (pair : AccessPair g) :
    ∀ other,¬g.toByteGraph.Observation g.po pair.readId other:=
  g.async_weak_no_observation _ _ _ _ _ pair.readOperation pair.readHere rfl

/-- rf/co cannot add an observation prefix from either of these weak async
endpoints. Every original explicit and completion proxy alternative remains. -/
theorem AccessPair.write_cause_iff_proxy {g : ExecutionGraph SymbolicByte} (pair : AccessPair g)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (byte : PhysicalByte) (other : Nat) :
    g.wgmmaAwareCause barriers mbarriers byte pair.writeId other ↔
      g.wgmmaAwareProxyPreserved barriers mbarriers byte pair.writeId other:=by
  constructor
  · rintro (direct | ⟨middle,observed,proxy⟩)
    · exact direct
    · exact False.elim (pair.write_no_observation middle observed)
  · exact Or.inl

theorem AccessPair.read_cause_iff_proxy {g : ExecutionGraph SymbolicByte} (pair : AccessPair g)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (byte : PhysicalByte) (other : Nat) :
    g.wgmmaAwareCause barriers mbarriers byte pair.readId other ↔
      g.wgmmaAwareProxyPreserved barriers mbarriers byte pair.readId other:=by
  constructor
  · rintro (direct | ⟨middle,observed,proxy⟩)
    · exact direct
    · exact False.elim (pair.read_no_observation middle observed)
  · exact Or.inl

#print axioms AccessPair.write_no_observation
#print axioms AccessPair.read_no_observation
#print axioms AccessPair.write_cause_iff_proxy
#print axioms AccessPair.read_cause_iff_proxy
end HopperMatmul.DescriptorBootstrap
