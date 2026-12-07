import Kernels.HopperMatmulParam.SourceEventFormsUnusedProof
import Kernels.HopperMatmulParam.WitnessBulkCompletionProtocolProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_no_expect_arrival
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness)
    (id : Nat) (record : MBarrierRecord) (count : Nat)
    (found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record) :
    record.operation ≠ .update (.expectArrival count) none := by
  obtain ⟨event,here,kind,family⟩ := matrix_graph_object_event_family p profile initial a b pre w id record found
  intro operation
  cases family with
  | «initialize» stage =>
    have records := EventKind.mbarrier.inj kind
    rw [←records] at operation
    cases operation
  | arrive tile =>
    rw [matrix_tile_arrival_kind] at kind
    have records := EventKind.mbarrier.inj kind
    rw [←records] at operation
    cases operation
  | completeCopy tile role =>
    rw [matrix_tile_copy_kind] at kind
    have records := EventKind.mbarrier.inj kind
    rw [←records] at operation
    cases operation
  | wait thread tile =>
    have records := EventKind.mbarrier.inj kind
    rw [←records] at operation
    cases operation

theorem matrix_no_async_arrival
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness)
    (id : Nat) (event : Event SymbolicByte) (record : MBarrierRecord)
    (count tx : Nat) (drop noComplete : Bool) (token : Option (BitVec 64))
    (here : (w.graph (matrixObserved p profile initial a b pre)).event? id = some event)
    (asynchronous : event.origin.asyncIdentity?.isSome)
    (kind : event.kind = .mbarrier record) :
    record.operation ≠ .update (.arrive count drop tx noComplete) token := by
  have found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record := by
    simp only [ExecutionGraph.mbarrier?,here,kind]
  obtain ⟨actual,actualHere,actualKind,family⟩ := matrix_graph_object_event_family p profile initial a b pre w id record found
  have equal : actual = event := Option.some.inj (actualHere.symm.trans here)
  subst event
  intro operation
  cases family with
  | «initialize» stage =>
    have records := EventKind.mbarrier.inj actualKind
    rw [←records] at operation
    cases operation
  | arrive tile =>
    rw [matrix_tile_arrival_origin] at asynchronous
    simp [EventOrigin.asyncIdentity?] at asynchronous
  | completeCopy tile role =>
    rw [matrix_tile_copy_kind] at actualKind
    have records := EventKind.mbarrier.inj actualKind
    rw [←records] at operation
    cases operation
  | wait thread tile =>
    have records := EventKind.mbarrier.inj actualKind
    rw [←records] at operation
    cases operation

theorem matrix_copy_mbarrier_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness)
    (matching : MBarrierMatching) :
    (w.graph (matrixObserved p profile initial a b pre)).CopyMBarrierProtocol matching := by
  let e := matrixObserved p profile initial a b pre
  have noIssue := graph_source_no_copy_mbarrier_issue p profile initial a b pre e
    (matrix_observed_complete p profile initial a b pre) w
  refine {
    arrival := ?_
    uniqueArrival := ?_
    reserve := ?_
    uniqueReserve := ?_
    reservationBeforeArrival := ?_
    arrivalProvenance := ?_
    reserveProvenance := ?_
  }
  · intro issue point record address increment found completion
    exact False.elim (noIssue issue point record found address increment completion)
  · intro issue first last firstArrival _
    obtain ⟨point,record,address,increment,control,found,completion,rest⟩ := firstArrival
    exact False.elim (noIssue issue point record found address increment completion)
  · intro issue point record address found completion
    exact False.elim (noIssue issue point record found address true completion)
  · intro issue first last firstReserve _
    obtain ⟨point,record,address,event,point',control,found,completion,rest⟩ := firstReserve
    exact False.elim (noIssue issue point record found address true completion)
  · intro issue reserve arrival reservation _
    obtain ⟨point,record,address,event,point',control,found,completion,rest⟩ := reservation
    exact False.elim (noIssue issue point record found address true completion)
  · intro id event record count drop tx noComplete token here asynchronous kind operation
    exact False.elim (matrix_no_async_arrival p profile initial a b pre w id event record count tx drop noComplete
      token here asynchronous kind operation)
  · intro id record count found operation
    exact False.elim (matrix_no_expect_arrival p profile initial a b pre w id record count found operation)

#print axioms matrix_no_expect_arrival
#print axioms matrix_no_async_arrival
#print axioms matrix_copy_mbarrier_protocol
end HopperMatmulParam.Witness
