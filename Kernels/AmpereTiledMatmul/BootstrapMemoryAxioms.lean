import Kernels.AmpereTiledMatmul.BootstrapBaseRanks
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem graph_no_proxy_fence (profile : MachineProfile) :
    ∀ id,(graph profile).proxyFence? id=none := by
  intro id
  unfold ExecutionGraph.proxyFence?
  cases he : (graph profile).event? id with
  | none=>rfl
  | some event=>
    have allowed:=graph_kind_allowed profile id event he
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp_all only [kindAllowed,Bool.false_eq_true]

theorem graph_no_source_bridge (profile : MachineProfile) (base : Rel Nat) (byte : PhysicalByte)
    (x fence : Nat) (proxy : Proxy) : ¬(graph profile).sourceProxyBridge base byte x fence proxy := by
  rintro ⟨event,record,source,he,hkind,_⟩
  exact allowed_no_proxy_fence event (graph_kind_allowed profile fence event he) record hkind

theorem graph_no_destination_bridge (profile : MachineProfile) (base : Rel Nat) (byte : PhysicalByte)
    (fence y : Nat) (proxy : Proxy) : ¬(graph profile).destinationProxyBridge base byte fence y proxy := by
  rintro ⟨event,record,destination,he,hkind,_⟩
  exact allowed_no_proxy_fence event (graph_kind_allowed profile fence event he) record hkind

theorem graph_no_directional_fences (profile : MachineProfile) (release acquire : Nat) (ax ay : ByteAddress) :
    ¬(graph profile).directionalProxyFences release acquire ax ay := by
  rintro ⟨rp,ap,rf,af,hr,_⟩
  rw [graph_no_proxy_fence profile] at hr
  cases hr

theorem proxy_rank_le (profile : MachineProfile) (swap : Bool)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (graph profile).proxyPreservedBaseFor
      ((graph profile).wgmmaAwareBaseCausality barriers mbarriers) byte x y) :
    regionRank profile swap x≤regionRank profile swap y := by
  rcases h with (bidirectional | directional) | completion
  · obtain ⟨ax,ay,px,py,_,_,_,_,path⟩:=bidirectional
    rcases path with ⟨_,_,_,base⟩ | ⟨_,_,_,base⟩ |
      ⟨_,fence,bridge,_⟩ | ⟨_,fence,bridge,_⟩ | ⟨fence,last,bridge,_⟩
    · exact base_rank_le profile swap barriers mbarriers x y base
    · exact base_rank_le profile swap barriers mbarriers x y base
    · exact False.elim (graph_no_source_bridge profile _ byte x fence px bridge)
    · exact False.elim (graph_no_destination_bridge profile _ byte fence y py bridge)
    · exact False.elim (graph_no_source_bridge profile _ byte x fence px bridge)
  · obtain ⟨ax,ay,release,acquire,_,_,_,_,fences,_⟩:=directional
    exact False.elim (graph_no_directional_fences profile release acquire ax ay fences)
  · obtain ⟨ax,ay,px,py,first,finish,_,_,_,_,_,before,comp,after⟩:=completion
    have left : regionRank profile swap x≤regionRank profile swap first := by
      rcases before with eq | base
      · exact Nat.le_of_eq (congrArg (regionRank profile swap) eq)
      · exact base_rank_le profile swap barriers mbarriers x first base
    have right : regionRank profile swap finish≤regionRank profile swap y := by
      rcases after with eq | base
      · exact Nat.le_of_eq (congrArg (regionRank profile swap) eq)
      · exact base_rank_le profile swap barriers mbarriers finish y base
    exact Nat.le_trans left (Nat.le_trans (completion_rank_le profile swap first finish comp) right)

theorem graph_no_observation (profile : MachineProfile) (x y : Nat) :
    ¬(graph profile).toByteGraph.Observation (graph profile).po x y := by
  intro h
  induction h with
  | direct _ rf=>
    obtain ⟨byte,hrf⟩:=rf
    cases hrf
  | throughRMW _ _ _ ihfirst ihlast=>exact ihfirst

theorem cause_rank_le (profile : MachineProfile) (swap : Bool)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (graph profile).wgmmaAwareCause barriers mbarriers byte x y) :
    regionRank profile swap x≤regionRank profile swap y := by
  have core:=(actual_cause_iff_core profile barriers mbarriers byte x y).mp h
  rcases core with proxy | ⟨middle,observation,proxy⟩
  · exact proxy_rank_le profile swap barriers mbarriers byte x y proxy
  · exact False.elim (graph_no_observation profile x middle observation)

theorem actual_unordered (profile : MachineProfile) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) (byte : PhysicalByte) :
    ¬(graph profile).wgmmaAwareCause barriers mbarriers byte 393 8 ∧
    ¬(graph profile).wgmmaAwareCause barriers mbarriers byte 8 393 := by
  constructor
  · intro h
    have bound:=cause_rank_le profile false barriers mbarriers byte 393 8 h
    rw [mixed_read_rank,mixed_write_rank] at bound
    change (2:Nat)≤1 at bound
    omega
  · intro h
    have bound:=cause_rank_le profile true barriers mbarriers byte 8 393 h
    rw [mixed_read_rank,mixed_write_rank] at bound
    change (2:Nat)≤1 at bound
    omega

theorem actual_mixed_race (profile : MachineProfile) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) :
    (graph profile).toByteGraph.dataRace (graph profile).po
      ((graph profile).wgmmaAwareCause barriers mbarriers) 393 8 :=
  actual_race_of_unordered profile ((graph profile).wgmmaAwareCause barriers mbarriers)
    (actual_unordered profile barriers mbarriers ⟨0,512⟩).1
    (actual_unordered profile barriers mbarriers ⟨0,512⟩).2

theorem actual_no_mixed_fails (profile : MachineProfile) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) :
    ¬(graph profile).toByteGraph.noMixedSizeRace (graph profile).po
      ((graph profile).wgmmaAwareCause barriers mbarriers) :=
  fun noMixed=>actual_mixed_nonuniform profile
    (noMixed 393 8 (actual_mixed_race profile barriers mbarriers))

/-- This discharges only the guarded memory field. Every other candidate
constraint and unified admission remain required for Consistent. -/
theorem actual_memory_axioms (profile : MachineProfile) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) :
    (graph profile).toByteGraph.MemoryAxioms (graph profile).po
      ((graph profile).wgmmaAwareCause barriers mbarriers) := by
  intro noMixed
  exact False.elim (actual_no_mixed_fails profile barriers mbarriers noMixed)

#print axioms graph_no_proxy_fence
#print axioms graph_no_source_bridge
#print axioms graph_no_destination_bridge
#print axioms graph_no_directional_fences
#print axioms proxy_rank_le
#print axioms graph_no_observation
#print axioms cause_rank_le
#print axioms actual_unordered
#print axioms actual_mixed_race
#print axioms actual_no_mixed_fails
#print axioms actual_memory_axioms
end AmpereTiledMatmul.ParameterDependencyForward
