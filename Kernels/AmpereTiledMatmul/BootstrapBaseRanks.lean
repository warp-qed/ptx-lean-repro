import Kernels.AmpereTiledMatmul.BootstrapRegionRanks
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

theorem issue_rank (profile : MachineProfile) (swap : Bool) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord)
    (h : (graph profile).asyncIssue? id=some (point,record)) :
    regionRank profile swap id=ctaRank swap point.thread.cta.block := by
  unfold ExecutionGraph.asyncIssue? at h
  cases he : (graph profile).event? id with
  | none=>simp only [he,reduceCtorEq] at h
  | some event=>
    rw [he] at h
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp only [ho,hk,reduceCtorEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact rank_program profile swap id event _ he ho

theorem async_identity_rank (profile : MachineProfile) (swap : Bool) (id : Nat)
    (event : Event SymbolicByte) (identity : AsyncIdentity)
    (he : (graph profile).event? id=some event)
    (hi : event.origin.asyncIdentity?=some identity) :
    regionRank profile swap id=ctaRank swap identity.issuer.cta.block := by
  cases ho : event.origin <;>
    simp only [EventOrigin.asyncIdentity?,ho,reduceCtorEq] at hi
  cases hi
  exact rank_async profile swap id event _ _ _ _ he ho

theorem effect_rank_equal (profile : MachineProfile) (swap : Bool) (issue effect : Nat)
    (h : (graph profile).asyncEffectOf issue effect) :
    regionRank profile swap effect=regionRank profile swap issue := by
  obtain ⟨point,record,event,hi,he,identity⟩:=h
  rw [async_identity_rank profile swap effect event record.identity he identity,
    issue_rank profile swap issue point record hi,
    (graph_issue_owner profile issue point record hi).1]

theorem copy_read_write_rank_equal (profile : MachineProfile) (swap : Bool) (read write : Nat)
    (h : (graph profile).copyReadWriteOrder read write) :
    regionRank profile swap read=regionRank profile swap write := by
  obtain ⟨issue,point,record,readOp,writeOp,_,_,hr,hw,_⟩:=h
  exact (effect_rank_equal profile swap issue read hr).trans
    (effect_rank_equal profile swap issue write hw).symm

theorem group_completion_rank_equal (profile : MachineProfile) (swap : Bool) (effect wait : Nat)
    (h : (graph profile).groupCompletionOrder effect wait) :
    regionRank profile swap effect=regionRank profile swap wait := by
  obtain ⟨issue,point,waitRecord,operation,required,effectOf,_⟩:=h
  obtain ⟨ip,record,wp,wr,commit,_,_,_,firstCommit,commitWait,_⟩:=required
  have issueWait : (graph profile).po issue wait :=
    (graph profile).po_transitive firstCommit.2.1 commitWait
  exact (effect_rank_equal profile swap issue effect effectOf).trans
    (po_rank_equal profile swap issue wait issueWait)

theorem ordinary_sw_rank_le (profile : MachineProfile) (swap : Bool) (matching : BarrierMatching)
    (x y : Nat) (h : (graph profile).ordinarySW matching x y) :
    regionRank profile swap x≤regionRank profile swap y := by
  rcases h with sc | barrier | release | completion
  · cases sc
  · exact Nat.le_of_eq (barrier_rank_equal profile swap matching x y barrier)
  · exact False.elim (graph_no_ordinary_acquire_release_sw profile x y release)
  · exact completion_rank_le profile swap x y completion

theorem copy_order_rank_le (profile : MachineProfile) (swap : Bool)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (x y : Nat) (h : (graph profile).copyAwareOrder barriers mbarriers x y) :
    regionRank profile swap x≤regionRank profile swap y := by
  rcases h with ordinary | release | mbarrier | issue | copy | group
  · exact ordinary_sw_rank_le profile swap barriers x y ordinary
  · exact False.elim (graph_no_copy_release_sw profile mbarriers x y release)
  · obtain ⟨object,ai,wi,ar,wr,wait,state,_,_,_,hr,_⟩:=mbarrier
    rw [graph_no_mbarrier profile] at hr
    cases hr
  · exact Nat.le_of_eq (effect_rank_equal profile swap x y issue.1).symm
  · exact Nat.le_of_eq (copy_read_write_rank_equal profile swap x y copy)
  · exact Nat.le_of_eq (group_completion_rank_equal profile swap x y group)

theorem copy_base_rank_le (profile : MachineProfile) (swap : Bool)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (x y : Nat) (h : (graph profile).copyAwareBaseCausality barriers mbarriers x y) :
    regionRank profile swap x≤regionRank profile swap y := by
  induction h with
  | edge h=>
    rcases h with po | copy
    · exact Nat.le_of_eq (po_rank_equal profile swap _ _ po)
    · exact copy_order_rank_le profile swap barriers mbarriers _ _ copy
  | tail _ h ih=>
    apply Nat.le_trans ih
    rcases h with po | copy
    · exact Nat.le_of_eq (po_rank_equal profile swap _ _ po)
    · exact copy_order_rank_le profile swap barriers mbarriers _ _ copy

theorem graph_no_wgmma_proxy_order (profile : MachineProfile) (x y : Nat) :
    ¬(graph profile).wgmmaProxyFenceOrder x y := by
  rintro ⟨operation,event,fence,memory,access,_,he,hkind,_⟩
  exact allowed_no_proxy_fence event (graph_kind_allowed profile x event he) fence hkind

theorem base_rank_le (profile : MachineProfile) (swap : Bool)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (x y : Nat) (h : (graph profile).wgmmaAwareBaseCausality barriers mbarriers x y) :
    regionRank profile swap x≤regionRank profile swap y := by
  induction h with
  | edge h=>
    rcases h with copy | proxy
    · exact copy_base_rank_le profile swap barriers mbarriers _ _ copy
    · exact False.elim (graph_no_wgmma_proxy_order profile _ _ proxy)
  | tail _ h ih=>
    apply Nat.le_trans ih
    rcases h with copy | proxy
    · exact copy_base_rank_le profile swap barriers mbarriers _ _ copy
    · exact False.elim (graph_no_wgmma_proxy_order profile _ _ proxy)

#print axioms issue_rank
#print axioms async_identity_rank
#print axioms effect_rank_equal
#print axioms copy_read_write_rank_equal
#print axioms group_completion_rank_equal
#print axioms ordinary_sw_rank_le
#print axioms copy_order_rank_le
#print axioms copy_base_rank_le
#print axioms graph_no_wgmma_proxy_order
#print axioms base_rank_le
end AmpereTiledMatmul.ParameterDependencyForward
