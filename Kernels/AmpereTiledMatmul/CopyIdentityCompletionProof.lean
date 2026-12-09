import Kernels.AmpereTiledMatmul.GraphSharedWriteProof
import Common.Proof.Execution.Collectives.AsyncProgramPointRules

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- An arbitrary classified copy write is the same real asynchronous event
as the completed copy found in that slice; origin uniqueness closes the gap. -/
theorem consistent_classified_copy_completed (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (isB : Bool)
    (id : Nat) (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).event? id=some event)
    (classified : SharedCopyWriteAt p thread isB
      (75+15*slice+(if isB then 4 else 3)) event access) :
    ∃ wait,(w.graph e).copyGroupCompletionOrder id wait ∧
      (w.graph e).asyncWait? wait=some
        (⟨(geometry p).threadId thread,75+15*slice+6,0,0⟩,⟨.copy,0,.full⟩) := by
  obtain ⟨writeA,writeB,effectA,effectB,wait,actualA,actualB,completedA,completedB,waited⟩:=
    consistent_actual_slice_copy_completion p profile initial a b pre e consistent complete w constraints
      thread active slice before
  cases isB with
  | false=>
    have same : id=effectA:=(w.graph e).async_origin_identity_is_unique constraints.asyncSlots
      id effectA event _ ((geometry p).threadId thread) (75+15*slice+3) 0 1
      actual actualA classified.1 rfl
    exact ⟨wait,by simpa only [same] using completedA,waited⟩
  | true=>
    have same : id=effectB:=(w.graph e).async_origin_identity_is_unique constraints.asyncSlots
      id effectB event _ ((geometry p).threadId thread) (75+15*slice+4) 0 1
      actual actualB classified.1 rfl
    exact ⟨wait,by simpa only [same] using completedB,waited⟩

/-- Recover a classified completed copy's real issue point and issue-to-data
edge. Completion family and identity ownership come from existing rules. -/
theorem completed_copy_actual_issue (g : ExecutionGraph SymbolicByte)
    (rules : g.AsyncIdentityRules) (effect wait : Nat) (event : Event SymbolicByte)
    (issuer : ThreadId) (instruction : Nat)
    (actual : g.event? effect=some event)
    (origin : event.origin=.asynchronous issuer instruction 0 1)
    (completed : g.copyGroupCompletionOrder effect wait) :
    ∃ issue point,g.programPoint issue=some point ∧ point.thread=issuer ∧
      point.instruction=instruction ∧ g.asyncIssueOrder issue effect := by
  obtain ⟨⟨issue,waitPoint,waitRecord,operation,required,effectOf,waitHere,memory,_⟩,
    outsidePoint,outsideRecord,outsideHere,family⟩:=completed
  obtain ⟨point,record,requiredPoint,requiredRecord,commit,issued,requiredWaited,completion,_⟩:=required
  have waitEq : requiredRecord=outsideRecord:=
    congrArg Prod.snd (Option.some.inj (requiredWaited.symm.trans outsideHere))
  have copyFamily : record.completion=.group .copy:=by
    rw [completion,waitEq,family]
  obtain ⟨effectPoint,effectRecord,effectEvent,effectIssued,effectHere,identity⟩:=effectOf
  have recordEq : effectRecord=record:=
    congrArg Prod.snd (Option.some.inj (effectIssued.symm.trans issued))
  have eventEq : effectEvent=event:=Option.some.inj (effectHere.symm.trans actual)
  rw [recordEq,eventEq,origin] at identity
  have identityEq : record.identity=⟨issuer,instruction,0⟩:=(Option.some.inj identity).symm
  have ownership:=rules.issueOwner issue point record issued
  have owner : point.thread=issuer:=
    ownership.1.symm.trans (congrArg AsyncIdentity.issuer identityEq)
  have clock : point.instruction=instruction:=
    ownership.2.symm.trans (congrArg AsyncIdentity.instruction identityEq)
  refine ⟨issue,point,g.async_issue_program_point issue point record issued,owner,clock,?_,?_,?_⟩
  · exact ⟨point,record,event,issued,actual,by simpa only [origin] using identity⟩
  · rw [memory];rfl
  · exact ⟨point,record,issued,by rw [copyFamily];decide⟩

#print axioms consistent_classified_copy_completed
#print axioms completed_copy_actual_issue
end AmpereTiledMatmul.Verification
