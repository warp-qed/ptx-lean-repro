import Kernels.AmpereTiledMatmul.SharedPhysicalAddressProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Actual writes from different K slices are ordered through the earlier
copy's real completion/publication and the later copy's real issue. -/
theorem classified_shared_writes_different_slices_base (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (sameCTA : ((geometry p).threadId first).cta=((geometry p).threadId second).cta)
    (firstSlice secondSlice : Nat) (firstBefore : firstSlice<p.k.toNat/16)
    (secondBefore : secondSlice<p.k.toNat/16) (earlier : firstSlice<secondSlice)
    (firstB secondB : Bool) (write nextWrite : Nat) (firstEvent secondEvent : Event SymbolicByte)
    (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph e).event? write=some firstEvent)
    (secondHere : (w.graph e).event? nextWrite=some secondEvent)
    (firstClass : SharedCopyWriteAt p first firstB
      (75+15*firstSlice+(if firstB then 4 else 3)) firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p second secondB
      (75+15*secondSlice+(if secondB then 4 else 3)) secondEvent secondAccess) :
    w.base e write nextWrite := by
  obtain ⟨firstWait,firstCompleted,firstWaited⟩:=
    consistent_classified_copy_completed p profile initial a b pre e consistent complete w constraints
      first firstActive firstSlice firstBefore firstB write firstEvent firstAccess firstHere firstClass
  obtain ⟨secondWait,secondCompleted,_⟩:=
    consistent_classified_copy_completed p profile initial a b pre e consistent complete w constraints
      second secondActive secondSlice secondBefore secondB nextWrite secondEvent secondAccess secondHere secondClass
  obtain ⟨issue,issuePoint,issueHere,owner,clock,issueEffect⟩:=
    completed_copy_actual_issue (w.graph e) constraints.asyncIdentities nextWrite secondWait secondEvent
      ((geometry p).threadId second) (75+15*secondSlice+(if secondB then 4 else 3))
      secondHere secondClass.1 secondCompleted
  have beforeIssue : w.base e write issue:=by
    apply consistent_slice_copy_publication_base p profile initial a b pre e consistent complete w constraints
      first second firstActive secondActive sameCTA firstSlice firstBefore write firstWait issue issuePoint
      firstCompleted firstWaited issueHere owner
    rw [clock]
    cases secondB <;> simp only [Bool.false_eq_true,reduceIte] <;> omega
  exact Rel.tc_trans beforeIssue (copy_issue_in_unified_base (w.graph e) w.barriers w.mbarriers issue nextWrite issueEffect)

#print axioms classified_shared_writes_different_slices_base
end AmpereTiledMatmul.Verification
