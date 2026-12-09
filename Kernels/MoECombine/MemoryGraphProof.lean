import Kernels.MoECombine.MemoryOriginProof
import Common.Proof.Execution.Memory.ScalarMemoryGraphRules
namespace MoECombine
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

noncomputable def graphContext (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    ScalarMemoryRegime.GraphContext (kernel p profile initial) where
  accepted:=program_data_profile
  parameterByte:=fun byte=>byte.allocation=3
  parameterImage:=by
    intro access space byte value physical
    obtain ⟨address,readValue,layout⟩:=physical
    have contains : access.footprint.contains address := by
      by_contra absent
      simp [MemoryAccess.atAddress,absent] at readValue
    have sameSpace:=contains.1.trans space
    simp only [kernel,memory,sameSpace] at layout
    split at layout
    · cases layout;rfl
    · cases layout
  globalImage:=by
    intro address byte space layout
    have global : p.arena.globalLayout address=some byte := by
      simpa only [kernel,memory,geometry,space] using layout
    rcases address with ⟨actualSpace,offset⟩
    cases space
    exact p.arena.global_not_parameter p.launch.device offset byte global

theorem complete_no_mixed_size_race (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    (e.toGraph rf co sc).toByteGraph.noMixedSizeRace (e.toGraph rf co sc).po
      ((e.toGraph rf co sc).wgmmaAwareCause barriers mbarriers) :=
  ScalarMemoryRegime.complete_no_mixed_size_race (kernel p profile initial)
    (graphContext p profile initial) e complete rf co sc barriers mbarriers

theorem parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value :=
  ScalarMemoryRegime.parameter_unwritten (kernel p profile initial) (graphContext p profile initial)
    e rf co sc ⟨3,offset⟩ rfl id value

theorem parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨3,offset⟩ :=
  ScalarMemoryRegime.parameter_untainted (kernel p profile initial) (graphContext p profile initial)
    e rf co sc cause ⟨3,offset⟩ rfl id

#print axioms graphContext
#print axioms complete_no_mixed_size_race
#print axioms parameter_unwritten
#print axioms parameter_untainted
end MoECombine
