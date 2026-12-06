import Kernels.HopperMatmul.SourceEventFrameGraphProof
import Kernels.HopperMatmul.DescriptorBootstrapBulkCompletionSiteProof
import Kernels.HopperMatmul.DescriptorBootstrapMBarrierRecordProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- All actual mbarrier events are retained before excluding an operation
that this concrete source does not execute. -/
theorem investigation_no_expect_arrival (w : ConsistencyWitness) (id : Nat)
    (control : MBarrierRecord) (count : Nat)
    (found : (w.graph e).mbarrier? id=some control) :
    control.operation≠.update (.expectArrival count) none:=by
  intro operation
  unfold ExecutionGraph.mbarrier? at found
  cases here : (w.graph e).event? id with
  | none=>simp [here] at found
  | some event=>
    have kind : event.kind=.mbarrier control:=by
      cases shape : event.kind <;> simp_all
    have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
    have projected : event∈mbarrierEvents e.events:=
      (mem_mbarrierEvents e.events event).mpr ⟨member,control,kind⟩
    rw [investigation_observed_mbarrier_events profile initial a b pre answers two tail e same] at projected
    obtain ⟨stage,site,source⟩:=diagnosticMBarrierInventory_has_site event projected
    have recordKind:=diagnosticBarrierSiteEvent_kind stage site
    have records : control=diagnosticBarrierRecord stage site.val:=
      EventKind.mbarrier.inj (kind.symm.trans ((congrArg Event.kind source).trans recordKind))
    rw [records] at operation
    change diagnosticBarrierOperation site.val=.update (.expectArrival count) none at operation
    unfold diagnosticBarrierOperation at operation
    split_ifs at operation <;> cases operation

/-- Every asynchronous mbarrier in this SAME candidate is a complete-tx,
so an asynchronous copy-arrival cannot be hidden outside the protocol. -/
theorem investigation_no_async_arrival (w : ConsistencyWitness) (id : Nat)
    (event : Event SymbolicByte) (control : MBarrierRecord) (count : Nat) (drop : Bool)
    (tx : Nat) (noComplete : Bool) (token : Option (BitVec 64))
    (here : (w.graph e).event? id=some event) (asynchronous : event.origin.asyncIdentity?.isSome)
    (kind : event.kind=.mbarrier control) :
    control.operation≠.update (.arrive count drop tx noComplete) token:=by
  intro operation
  obtain ⟨stage,role,source⟩:=investigation_async_mbarrier_source profile initial a b pre answers two tail e same
    w id event control here asynchronous kind
  rw [source] at kind
  have records:=EventKind.mbarrier.inj kind
  subst control
  cases operation

/-- Original seven-field cp.async.mbarrier protocol. The actual issue and
both internal update families are absent by source provenance, not by an
unchecked empty matching or by dropping protocol fields. -/
theorem investigation_copy_mbarrier_protocol (w : ConsistencyWitness) :
    (w.graph e).CopyMBarrierProtocol w.mbarriers:=by
  have complete : e.execution.Complete:=by
    rw [same]
    exact (investigation_execution_complete profile initial a b pre answers two tail).1
  have noIssue:=graph_source_no_copy_mbarrier_issue params profile initial e complete w
  have noArrival (issue arrival : Nat) : ¬(w.graph e).copyMBarrierArrivalOf issue arrival:=by
    rintro ⟨point,record,address,increment,control,found,family,rest⟩
    exact noIssue issue point record found address increment family
  have noReserve (issue reserve : Nat) : ¬(w.graph e).copyMBarrierReserveOf issue reserve:=by
    rintro ⟨point,record,address,event,reservePoint,control,found,family,rest⟩
    exact noIssue issue point record found address true family
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro issue point record address increment found family
    exact False.elim (noIssue issue point record found address increment family)
  · intro issue first last left right
    exact False.elim (noArrival issue first left)
  · intro issue point record address found family
    exact False.elim (noIssue issue point record found address true family)
  · intro issue first last left right
    exact False.elim (noReserve issue first left)
  · intro issue reserve arrival reservation completion
    exact False.elim (noReserve issue reserve reservation)
  · intro id event control count drop tx noComplete token here asynchronous kind operation
    exact False.elim (investigation_no_async_arrival profile initial a b pre answers two tail e same
      w id event control count drop tx noComplete token here asynchronous kind operation)
  · intro id control count found operation
    exact False.elim (investigation_no_expect_arrival profile initial a b pre answers two tail e same
      w id control count found operation)
end Actual
#print axioms investigation_no_expect_arrival
#print axioms investigation_no_async_arrival
#print axioms investigation_copy_mbarrier_protocol
end HopperMatmul.DescriptorBootstrap
