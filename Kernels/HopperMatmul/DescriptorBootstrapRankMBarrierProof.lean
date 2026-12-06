import Kernels.HopperMatmul.DescriptorBootstrapRankProgramProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticMBarrierRank (stage : Fin 2) (index : Nat) : DiagnosticRank:=
  if index=0 then (8+stage.val,1,0)
  else if index=1 then (13+3*stage.val,1,0)
  else if index=2 then (14+3*stage.val,2,0)
  else if index=3 then (15+3*stage.val,2,0)
  else (33+25*stage.val,1,0)

theorem diagnostic_site_score (stage : Fin 2) (site : Fin 132) :
    diagnosticEventScore (diagnosticBarrierSiteEvent stage site)=diagnosticMBarrierRank stage site.val:=by
  by_cases zero : site.val=0
  · simp [diagnosticBarrierSiteEvent,zero,initializationEvent,diagnosticEventScore,
      diagnosticNormalizedClock,diagnosticMBarrierRank]
  by_cases one : site.val=1
  · simp [diagnosticBarrierSiteEvent,zero,one,diagnosticThreadArrivalEvent,diagnosticEventScore,
      diagnosticNormalizedClock,diagnosticMBarrierRank]
  by_cases two : site.val=2
  · simp [diagnosticBarrierSiteEvent,zero,one,two,diagnosticCompleteEvent,diagnosticCopyClock,
      diagnosticEventScore,diagnosticNormalizedClock,diagnosticMBarrierRank]
  by_cases three : site.val=3
  · simp [diagnosticBarrierSiteEvent,zero,one,two,three,diagnosticCompleteEvent,diagnosticCopyClock,
      diagnosticEventScore,diagnosticNormalizedClock,diagnosticMBarrierRank,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] <;> omega
  simp only [diagnosticBarrierSiteEvent,zero,one,two,three,reduceIte,successfulAcquireEvent,diagnosticEventScore,
    diagnosticMBarrierRank]
  rw [diagnostic_wait_normalized_clock]

theorem diagnosticMBarrierRank_strict_implies_index (stage : Fin 2) (first last : Nat)
    (order : DiagnosticRankBefore (diagnosticMBarrierRank stage first) (diagnosticMBarrierRank stage last)) :
    first<last:=by
  by_contra unordered
  have backwards : last≤first:=by omega
  unfold DiagnosticRankBefore diagnosticMBarrierRank at order
  split_ifs at order <;> simp_all <;> omega

theorem diagnosticMBarrierRank_low_before_wait (stage : Fin 2) (first last : Nat)
    (small : first<4) (large : 4≤last) :
    DiagnosticRankBefore (diagnosticMBarrierRank stage first) (diagnosticMBarrierRank stage last):=by
  have choices : first=0 ∨ first=1 ∨ first=2 ∨ first=3:=by omega
  have n0 : last≠0:=by omega
  have n1 : last≠1:=by omega
  have n2 : last≠2:=by omega
  have n3 : last≠3:=by omega
  rcases choices with rfl | rfl | rfl | rfl <;>
    simp [diagnosticMBarrierRank,n0,n1,n2,n3,DiagnosticRankBefore] <;> omega

theorem diagnosticBarrierRecord_release_small (stage : Fin 2) (index : Nat)
    (release : (diagnosticBarrierRecord stage index).hasRelease=true) : index<4:=by
  unfold diagnosticBarrierRecord diagnosticBarrierOperation MBarrierRecord.hasRelease at release
  split_ifs at release <;> simp_all <;> omega

theorem diagnosticBarrierOperation_wait_large (index : Nat) (wait : MBarrierWaitRecord)
    (operation : diagnosticBarrierOperation index=.wait wait) : 4 ≤ index:=by
  by_contra small
  have choices : index=0 ∨ index=1 ∨ index=2 ∨ index=3:=by omega
  rcases choices with rfl | rfl | rfl | rfl <;> simp [diagnosticBarrierOperation] at operation

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem investigation_site_graph_score (stage : Fin 2) (site : Fin 132) :
    diagnosticGraphScore (diagnosticGraph e)
      ((diagnosticGraph e).indexOfEvent (diagnosticBarrierSiteEvent stage site))=
      diagnosticMBarrierRank stage site.val:=by
  have here:=investigation_site_event_index profile initial a b pre answers two tail e same stage site
  simp only [diagnosticGraphScore,here,diagnostic_site_score]

/-- The original phase SW edge strictly increases the real source ranking
under the concrete history. No base-compatibility premise is used. -/
theorem investigation_phase_sw_rank_strict (first last : Nat)
    (edge : (diagnosticGraph e).mbarrierPhaseSW (diagnosticMBarrierMatching (diagnosticGraph e)) first last) :
    DiagnosticRankBefore (diagnosticGraphScore (diagnosticGraph e) first) (diagnosticGraphScore (diagnosticGraph e) last):=by
  obtain ⟨object,ai,wi,ar,wr,wait,state,firstPos,lastPos,indexOrder,firstRec,lastRec,release,acquire,operation,active,epoch,observes,strong⟩:=edge
  obtain ⟨stageA,siteA,objectA,indexA,idA,recordA⟩:=
    investigation_history_record_data profile initial a b pre answers two tail e same object ai first ar firstPos firstRec
  obtain ⟨stageB,siteB,objectB,indexB,idB,recordB⟩:=
    investigation_history_record_data profile initial a b pre answers two tail e same object wi last wr lastPos lastRec
  have stages:=stage_object_injective (objectA.symm.trans objectB)
  subst stageB
  have small:=diagnosticBarrierRecord_release_small stageA siteA.val (by simpa only [recordA] using release)
  have large:=diagnosticBarrierOperation_wait_large siteB.val wait (by simpa only [recordB,diagnosticBarrierRecord] using operation)
  rw [idA,idB,investigation_site_graph_score profile initial a b pre answers two tail e same,
    investigation_site_graph_score profile initial a b pre answers two tail e same]
  exact diagnosticMBarrierRank_low_before_wait stageA siteA.val siteB.val small large
end Actual

#print axioms diagnostic_site_score
#print axioms diagnosticMBarrierRank_strict_implies_index
#print axioms diagnosticMBarrierRank_low_before_wait
#print axioms diagnosticBarrierRecord_release_small
#print axioms diagnosticBarrierOperation_wait_large
#print axioms investigation_site_graph_score
#print axioms investigation_phase_sw_rank_strict
end HopperMatmul.DescriptorBootstrap
