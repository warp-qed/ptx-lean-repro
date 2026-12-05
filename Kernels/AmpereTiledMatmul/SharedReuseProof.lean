import Kernels.AmpereTiledMatmul.SharedPublicationProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Ordinary cp.async data has its specified issue-to-data edge. WGMMA and
implicit complete-tx control are not included in this lemma. -/
theorem copy_issue_in_unified_base (g : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (issue effect : Nat) (ordered : g.asyncIssueOrder issue effect) :
    g.wgmmaAwareBaseCausality barriers mbarriers issue effect :=
  g.copy_aware_base_subset_wgmma_base barriers mbarriers
    (Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ordered))))))

/-- A peer's next actual copy cannot overwrite shared data before the current
slice's actual reads and reuse barrier. Sparse matching labels are retained. -/
theorem consistent_slice_shared_reuse_base (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (slice : Nat) (before : slice<p.k.toNat/16)
    (read issue effect : Nat) (readPoint issuePoint : ProgramPoint)
    (reading : (w.graph e).programPoint read=some readPoint)
    (readOwner : readPoint.thread=(geometry p).threadId first)
    (readEarlier : readPoint.instruction<75+15*slice+11)
    (issuing : (w.graph e).programPoint issue=some issuePoint)
    (issueOwner : issuePoint.thread=(geometry p).threadId second)
    (issueLater : 75+15*slice+11< issuePoint.instruction)
    (issueEffect : (w.graph e).asyncIssueOrder issue effect) :
    w.base e read effect := by
  obtain ⟨_,_,arrive,_,_,_,arrived,_⟩:=
    consistent_actual_slice_barrier_pairs p profile initial a b pre e consistent complete w constraints first firstActive slice before
  obtain ⟨_,_,_,ret,_,_,_,returned⟩:=
    consistent_actual_slice_barrier_pairs p profile initial a b pre e consistent complete w constraints second secondActive slice before
  have synchronized : (w.graph e).barrierSW w.barriers arrive ret:=
    consistent_slice_barrier_synchronizes p profile initial a b pre e consistent complete w constraints
      first second firstActive secondActive sameCTA slice before (1 : Fin 2) arrive ret arrived returned
  obtain ⟨arrivalEvent,arrivalHere,arrivalOrigin,_⟩:=(w.graph e).arrival_info arrive
    ⟨(geometry p).threadId first,75+15*slice+11,0,0⟩ ⟨0,none,true⟩ arrived
  obtain ⟨returnEvent,returnHere,returnOrigin,_⟩:=(w.graph e).return_info ret
    ⟨(geometry p).threadId second,75+15*slice+11,1,1⟩ ⟨0,none,true⟩ returned
  have arrivalPoint : (w.graph e).programPoint arrive=some ⟨(geometry p).threadId first,75+15*slice+11,0,0⟩:=by
    simp [ExecutionGraph.programPoint,arrivalHere,Event.programPoint,arrivalOrigin,EventOrigin.programPoint]
  have returnPoint : (w.graph e).programPoint ret=some ⟨(geometry p).threadId second,75+15*slice+11,1,1⟩:=by
    simp [ExecutionGraph.programPoint,returnHere,Event.programPoint,returnOrigin,EventOrigin.programPoint]
  have readArrival : (w.graph e).po read arrive:=
    ⟨_,_,reading,arrivalPoint,readOwner,Or.inl readEarlier⟩
  have returnIssue : (w.graph e).po ret issue:=
    ⟨_,_,returnPoint,issuing,issueOwner.symm,Or.inl issueLater⟩
  exact Rel.tc_trans ((w.graph e).po_into_wgmma_base w.barriers w.mbarriers readArrival)
    (Rel.tc_trans (barrier_synchronization_in_unified_base (w.graph e) w.barriers w.mbarriers arrive ret synchronized)
      (Rel.tc_trans ((w.graph e).po_into_wgmma_base w.barriers w.mbarriers returnIssue)
        (copy_issue_in_unified_base (w.graph e) w.barriers w.mbarriers issue effect issueEffect)))

#print axioms copy_issue_in_unified_base
#print axioms consistent_slice_shared_reuse_base
end AmpereTiledMatmul.Verification
