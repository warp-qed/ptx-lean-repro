import Kernels.HopperMatmul.DescriptorBootstrapBulkIssueGraphProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem diagnostic_async_mbarrier_site_is_complete (stage : Fin 2) (site : Fin 132)
    (asynchronous : (diagnosticBarrierSiteEvent stage site).origin.asyncIdentity?.isSome) :
    ∃ role : Fin 2,diagnosticBarrierSiteEvent stage site=diagnosticCompleteEvent stage role:=by
  by_cases zero : site.val=0
  · simp [diagnosticBarrierSiteEvent,zero,initializationEvent,EventOrigin.asyncIdentity?] at asynchronous
  by_cases one : site.val=1
  · simp [diagnosticBarrierSiteEvent,zero,one,diagnosticThreadArrivalEvent,EventOrigin.asyncIdentity?] at asynchronous
  by_cases two : site.val=2
  · exact ⟨0,by simp [diagnosticBarrierSiteEvent,zero,one,two]⟩
  by_cases three : site.val=3
  · exact ⟨1,by simp [diagnosticBarrierSiteEvent,zero,one,two,three]⟩
  simp [diagnosticBarrierSiteEvent,zero,one,two,three,successfulAcquireEvent,EventOrigin.asyncIdentity?] at asynchronous

/-- A completion's actual source identity uniquely identifies its transfer
among the four retained source calls. No count or address witness is chosen. -/
theorem diagnosticCompleteEvent_identity_injective (stageA roleA stageB roleB : Fin 2)
    (equal : (diagnosticCompleteEvent stageA roleA).origin.asyncIdentity?=
      (diagnosticCompleteEvent stageB roleB).origin.asyncIdentity?) :
    diagnosticCompleteEvent stageA roleA=diagnosticCompleteEvent stageB roleB:=by
  have identities : (⟨(geometry params).threadId (coord params 0),diagnosticCopyClock stageA roleA,0⟩:AsyncIdentity)=
      ⟨(geometry params).threadId (coord params 0),diagnosticCopyClock stageB roleB,0⟩:=by
    exact Option.some.inj equal
  have clock:=congrArg AsyncIdentity.instruction identities
  change diagnosticCopyClock stageA roleA=diagnosticCopyClock stageB roleB at clock
  unfold diagnosticCopyClock at clock
  have ha:=stageA.isLt
  have hb:=stageB.isLt
  have ra:=roleA.isLt
  have rb:=roleB.isLt
  have stages : stageA=stageB:=Fin.ext (by omega)
  have roles : roleA=roleB:=Fin.ext (by omega)
  rw [stages,roles]

private theorem mbarrier_kind_of_lookup (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (event : Event SymbolicByte) (record : MBarrierRecord) (here : graph.event? id=some event)
    (found : graph.mbarrier? id=some record) : event.kind=.mbarrier record:=by
  cases kind : event.kind <;> simp_all [ExecutionGraph.mbarrier?]

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- All asynchronous barrier records in the WHOLE actual observed graph are
one of the four real complete-tx events. -/
theorem investigation_async_mbarrier_source (w : ConsistencyWitness) (id : Nat)
    (event : Event SymbolicByte) (record : MBarrierRecord) (here : (w.graph e).event? id=some event)
    (asynchronous : event.origin.asyncIdentity?.isSome) (kind : event.kind=.mbarrier record) :
    ∃ stage role : Fin 2,event=diagnosticCompleteEvent stage role:=by
  have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have projected : event∈mbarrierEvents e.events:=(mem_mbarrierEvents e.events event).mpr ⟨member,record,kind⟩
  rw [investigation_observed_mbarrier_events profile initial a b pre answers two tail e same] at projected
  obtain ⟨stage,site,source⟩:=diagnosticMBarrierInventory_has_site event projected
  obtain ⟨role,complete⟩:=diagnostic_async_mbarrier_site_is_complete stage site (by simpa only [←source] using asynchronous)
  exact ⟨stage,role,source.trans complete⟩

/-- Source view of any alleged bulk completion, retaining the ACTUAL event
and its issue-owned async identity. -/
theorem investigation_bulk_completion_source (w : ConsistencyWitness) (issue complete : Nat)
    (owned : (w.graph e).bulkCompleteTxOf issue complete) :
    ∃ stage role : Fin 2,(w.graph e).event? complete=some (diagnosticCompleteEvent stage role):=by
  obtain ⟨point,record,address,bytes,control,issueHere,completion,effect,controlHere,rest⟩:=owned
  obtain ⟨actual,actualRecord,event,actualHere,here,identity⟩:=effect
  have asynchronous : event.origin.asyncIdentity?.isSome:=by rw [identity];rfl
  have kind:=mbarrier_kind_of_lookup (w.graph e) complete event control here controlHere
  obtain ⟨stage,role,source⟩:=investigation_async_mbarrier_source profile initial a b pre answers two tail e same
    w complete event control here asynchronous kind
  exact ⟨stage,role,by rw [source] at here;exact here⟩
end Actual

#print axioms diagnostic_async_mbarrier_site_is_complete
#print axioms diagnosticCompleteEvent_identity_injective
#print axioms investigation_async_mbarrier_source
#print axioms investigation_bulk_completion_source
end HopperMatmul.DescriptorBootstrap
