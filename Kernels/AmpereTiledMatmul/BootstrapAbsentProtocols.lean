import Kernels.AmpereTiledMatmul.BootstrapBarrierProtocol
import Common.PTX.PlainEventRules
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem graph_no_placement (profile : MachineProfile) : ∀ id,(graph profile).placementRead? id=none := by
  intro id
  cases he : (graph profile).event? id with
  | none=>simp [ExecutionGraph.placementRead?,he]
  | some event=>
    have allowed:=graph_kind_allowed profile id event he
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp_all [ExecutionGraph.placementRead?,kindAllowed]

theorem graph_no_shuffle (profile : MachineProfile) : ∀ id,(graph profile).shuffle? id=none := by
  intro id
  cases he : (graph profile).event? id with
  | none=>simp [ExecutionGraph.shuffle?,he]
  | some event=>
    have allowed:=graph_kind_allowed profile id event he
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp_all [ExecutionGraph.shuffle?,Event.shuffle?,kindAllowed]

theorem graph_no_wgmma_issue (profile : MachineProfile) : ∀ id,(graph profile).wgmmaIssue? id=none := by
  intro id
  cases he : (graph profile).event? id with
  | none=>simp [ExecutionGraph.wgmmaIssue?,he]
  | some event=>
    have allowed:=graph_kind_allowed profile id event he
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp_all [ExecutionGraph.wgmmaIssue?,kindAllowed]

theorem graph_no_wgmma_control (profile : MachineProfile) : ∀ id,(graph profile).wgmmaControl? id=none := by
  intro id
  cases he : (graph profile).event? id with
  | none=>simp [ExecutionGraph.wgmmaControl?,he]
  | some event=>
    have allowed:=graph_kind_allowed profile id event he
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp_all [ExecutionGraph.wgmmaControl?,kindAllowed]

theorem graph_no_mbarrier_kind (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (record : MBarrierRecord) (he : (graph profile).event? id=some event) :
    event.kind≠.mbarrier record := by
  intro eq
  have allowed:=graph_kind_allowed profile id event he
  simp [eq,kindAllowed] at allowed

theorem graph_issue_copy (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (record : AsyncIssueRecord) (h : (graph profile).asyncIssue? id=some (point,record)) :
    record.completion=.group .copy := by
  unfold ExecutionGraph.asyncIssue? at h
  cases he : (graph profile).event? id with
  | none=>simp only [he,reduceCtorEq] at h
  | some event=>
    have allowed:=graph_kind_allowed profile id event he
    rw [he] at h
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp only [ho,hk,reduceCtorEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp only [kindAllowed,hk] at allowed
    cases hc : record.completion with
    | group family=>cases family <;> simp_all
    | mbarrier _ _=>simp_all
    | copyMBarrier _ _=>simp_all

theorem actual_mbarrier_protocol (profile : MachineProfile) :
    (graph profile).MBarrierProtocol ExecutionGraph.emptyMBarrierMatching := by
  constructor
  · intro object;simp [ExecutionGraph.emptyMBarrierMatching]
  · intro id record hm
    rw [graph_no_mbarrier profile] at hm
    cases hm
  · intros;simp_all [ExecutionGraph.mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]
  · intro object;rfl
  · intros;simp_all [ExecutionGraph.mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]
  · intros;simp_all [ExecutionGraph.mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]
  · intros;simp_all [ExecutionGraph.mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]
  · intros;simp_all [ExecutionGraph.mbarrierPosition,ExecutionGraph.emptyMBarrierMatching]

theorem actual_shuffle_protocol (profile : MachineProfile) (matching : ShuffleMatching) :
    (graph profile).ShuffleRules (geometry params) matching := by
  constructor <;> intros <;> simp_all [graph_no_shuffle profile]

theorem actual_wgmma_protocol (profile : MachineProfile) (matching : WgmmaMatching)
    (controls : WgmmaControlMatching) (cause : PhysicalByte → Rel Nat) :
    (graph profile).WgmmaProtocol (execution profile) matching controls cause := by
  constructor
  · constructor <;> intros <;> simp_all [graph_no_wgmma_issue profile]
  · constructor <;> intros <;> simp_all [graph_no_wgmma_control profile]
  · simp [ExecutionGraph.WgmmaResultRule,graph_no_wgmma_issue profile]

theorem actual_no_complete_tx (profile : MachineProfile) (issue complete : Nat) :
    ¬(graph profile).bulkCompleteTxOf issue complete := by
  rintro ⟨point,record,address,bytes,control,_,_,_,hm,_⟩
  rw [graph_no_mbarrier profile] at hm
  cases hm

theorem actual_bulk_completion (profile : MachineProfile) : (graph profile).BulkCompletionProtocol := by
  constructor
  · intro issue point record address bytes hi hc
    rw [graph_issue_copy profile issue point record hi] at hc
    cases hc
  · intro issue a b ha _
    exact False.elim (actual_no_complete_tx profile issue a ha)
  · intro id event record count he _ hkind _
    exact False.elim (graph_no_mbarrier_kind profile id event record he hkind)

theorem actual_no_copy_arrival (profile : MachineProfile) (issue arrival : Nat) :
    ¬(graph profile).copyMBarrierArrivalOf issue arrival := by
  rintro ⟨_,_,_,_,control,_,_,_,hm,_⟩
  rw [graph_no_mbarrier profile] at hm
  cases hm

theorem actual_no_copy_reserve (profile : MachineProfile) (issue reserve : Nat) :
    ¬(graph profile).copyMBarrierReserveOf issue reserve := by
  rintro ⟨_,_,_,event,_,control,_,_,he,_,_,_,hk,_⟩
  exact graph_no_mbarrier_kind profile reserve event control he hk

theorem actual_copy_mbarrier_completion (profile : MachineProfile) :
    (graph profile).CopyMBarrierProtocol ExecutionGraph.emptyMBarrierMatching := by
  constructor
  · intro issue point record address increment hi hc
    rw [graph_issue_copy profile issue point record hi] at hc
    cases hc
  · intro issue a b ha _
    exact False.elim (actual_no_copy_arrival profile issue a ha)
  · intro issue point record address hi hc
    rw [graph_issue_copy profile issue point record hi] at hc
    cases hc
  · intro issue a b ha _
    exact False.elim (actual_no_copy_reserve profile issue a ha)
  · intro issue reserve arrival _ ha
    exact False.elim (actual_no_copy_arrival profile issue arrival ha)
  · intro id event control count drop tx noComplete token he _ hkind _
    exact False.elim (graph_no_mbarrier_kind profile id event control he hkind)
  · intro id control count hm _
    rw [graph_no_mbarrier profile] at hm
    cases hm

#print axioms graph_no_placement
#print axioms graph_no_shuffle
#print axioms graph_no_wgmma_issue
#print axioms graph_no_wgmma_control
#print axioms graph_no_mbarrier_kind
#print axioms graph_issue_copy
#print axioms actual_mbarrier_protocol
#print axioms actual_shuffle_protocol
#print axioms actual_wgmma_protocol
#print axioms actual_no_complete_tx
#print axioms actual_bulk_completion
#print axioms actual_no_copy_arrival
#print axioms actual_no_copy_reserve
#print axioms actual_copy_mbarrier_completion
end AmpereTiledMatmul.ParameterDependencyForward
