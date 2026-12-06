import Kernels.HopperMatmulParam.SourceBarrierSynchronizationProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The actual copy's implicit release.cluster complete-tx and this kernel's
acquire.cta wait are mutually in scope. Identity ownership supplies the real
issuer; no ordering from issue to implicit completion is introduced. -/
theorem source_bulk_complete_tx_successful_wait_strong
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (issuer thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (issue complete waitId waitClock : Nat) (point : ProgramPoint) (issueRecord : AsyncIssueRecord)
    (issueHere : (w.graph e).asyncIssue? issue=some (point,issueRecord))
    (emitter : point.thread=(geometry p).threadId issuer)
    (own : (w.graph e).bulkCompleteTxOf issue complete)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock)) :
    (w.graph e).strong complete waitId := by
  obtain ⟨actualPoint,actualRecord,address,bytes,control,actualHere,completion,effect,
    controlHere,controlAddress,controlOperation,release,scope⟩:=own
  obtain ⟨effectPoint,effectRecord,event,effectHere,eventHere,identity⟩:=effect
  have pairEq:=(Option.some.inj (effectHere.symm.trans issueHere))
  have recordEq : effectRecord=issueRecord:=congrArg Prod.snd pairEq
  have effectIdentity : event.origin.asyncIdentity?=some issueRecord.identity := by
    rw [←recordEq];exact identity
  have owner:=constraints.asyncIdentities.issueOwner issue point issueRecord issueHere
  have participant : event.origin.participant=.gpuThread ((geometry p).threadId issuer) := by
    cases origin : event.origin with
    | asynchronous actualIssuer instruction agent slot=>
      have equal : (⟨actualIssuer,instruction,agent⟩ : AsyncIdentity)=issueRecord.identity := by
        simpa only [origin,EventOrigin.asyncIdentity?,Option.some.injEq] using effectIdentity
      have issuerEq:=congrArg AsyncIdentity.issuer equal
      simp only [origin,EventOrigin.participant]
      exact congrArg Participant.gpuThread (issuerEq.trans (owner.1.trans emitter))
    | program actual=>simp [origin,EventOrigin.asyncIdentity?] at effectIdentity
    | observer launch address=>simp [origin,EventOrigin.asyncIdentity?] at effectIdentity
    | boundary launch=>simp [origin,EventOrigin.asyncIdentity?] at effectIdentity
  have kind : event.kind=.mbarrier control := by
    unfold ExecutionGraph.mbarrier? at controlHere
    rw [eventHere] at controlHere
    cases actualKind : event.kind <;> simp_all
  refine ⟨event,successfulAcquireEvent p thread counter waitClock,eventHere,waitHere,?_⟩
  simp only [Event.morallyStrong,Event.memory?,kind,successfulAcquireEvent]
  refine ⟨Or.inr (Or.inr ⟨.cluster,.cta,?_,rfl,?_,?_⟩),?_⟩
  · simp [Event.scope?,kind,scope]
  · rw [participant]
    change ((geometry p).threadId issuer).cta.cluster=((geometry p).threadId thread).cta.cluster
    rw [thread_cta,thread_cta]
  · rw [participant]
    change ((geometry p).threadId thread).cta=((geometry p).threadId issuer).cta
    rw [thread_cta,thread_cta]
  · simp [Event.proxy,kind]

#print axioms source_bulk_complete_tx_successful_wait_strong
end HopperMatmulParam
