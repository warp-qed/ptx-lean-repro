import Kernels.AmpereTiledMatmul.BootstrapConflict
import Common.PTX.CopyWaitCausalityRules
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

def kindAllowed : EventKind SymbolicByte → Bool
  | .memory op=>op.attributes.proxy == .generic &&
      (op.attributes.semantics == .weak || op.attributes.semantics == .relaxed)
  | .asyncIssue r=>match r.completion with | .group .copy=>true | _=>false
  | .asyncCommit family=>family == .copy
  | .asyncWait wait=>wait.family == .copy
  | .barrierArrive _ | .barrierReturn _ | .ldMatrix _ | .mma16816 _ |
    .threadStart | .threadExit | .boundary _=>true
  | _=>false

theorem thread_kinds_allowed (cta : Fin 2) (lane : Fin 32) :
    (threadSequence cta lane).all (fun event=>kindAllowed event.kind)=true := by
  fin_cases cta <;> rfl

theorem graph_kinds_allowed (profile : MachineProfile) :
    (graph profile).events.all (fun event=>kindAllowed event.kind)=true := by
  have body : ((List.finRange 2).flatMap (fun cta=>
      (List.finRange 32).flatMap (fun lane=>threadSequence cta lane))).all
      (fun event=>kindAllowed event.kind)=true := by
    apply List.all_eq_true.mpr
    intro event member
    obtain ⟨cta,_,member⟩:=List.mem_flatMap.mp member
    obtain ⟨lane,_,member⟩:=List.mem_flatMap.mp member
    exact (List.all_eq_true.mp (thread_kinds_allowed cta lane)) event member
  have observer : (observed profile).observerEvents.all (fun event=>kindAllowed event.kind)=true := by
    apply List.all_eq_true.mpr
    intro event member
    change event∈(observed profile).domain.sites.map
      (fun site=>observerEvent params.launch site ((observed profile).observed site.physical)) at member
    obtain ⟨site,_,eq⟩:=List.mem_map.mp member
    rw [←eq]
    rfl
  rw [graph_events]
  simp only [List.all_append,List.all_cons,List.all_nil]
  rw [body,observer]
  rfl

theorem graph_kind_allowed (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) : kindAllowed event.kind=true :=
  (List.all_eq_true.mp (graph_kinds_allowed profile)) event (List.mem_of_getElem? he)

theorem graph_no_mbarrier (profile : MachineProfile) :
    ∀ id,(graph profile).mbarrier? id=none := by
  intro id
  unfold ExecutionGraph.mbarrier?
  cases he : (graph profile).event? id with
  | none=>rfl
  | some event=>
    have allowed:=graph_kind_allowed profile id event he
    cases hk : event.kind <;> simp_all only [kindAllowed,Bool.false_eq_true]

theorem graph_copy_waits (profile : MachineProfile) :
    ∀ id point wait,(graph profile).asyncWait? id=some (point,wait) → wait.family=.copy := by
  intro id point wait h
  unfold ExecutionGraph.asyncWait? at h
  cases he : (graph profile).event? id with
  | none=>simp only [he,reduceCtorEq] at h
  | some event=>
    have allowed:=graph_kind_allowed profile id event he
    rw [he] at h
    cases ho : event.origin <;> cases hk : event.kind <;>
      simp only [ho,hk,reduceCtorEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simpa only [kindAllowed,hk,beq_iff_eq] using allowed

theorem actual_cause_iff_core (profile : MachineProfile)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (byte : PhysicalByte) (x y : Nat) :
    (graph profile).wgmmaAwareCause barriers mbarriers byte x y ↔
      (graph profile).causeForBase
        ((graph profile).wgmmaAwareBaseCausality barriers mbarriers) byte x y :=
  (graph profile).wgmmaAwareCause_iff_copy_waits_only barriers mbarriers
    (graph_no_mbarrier profile) (graph_copy_waits profile) byte x y

#print axioms thread_kinds_allowed
#print axioms graph_kinds_allowed
#print axioms graph_kind_allowed
#print axioms graph_no_mbarrier
#print axioms graph_copy_waits
#print axioms actual_cause_iff_core
end AmpereTiledMatmul.ParameterDependencyForward
