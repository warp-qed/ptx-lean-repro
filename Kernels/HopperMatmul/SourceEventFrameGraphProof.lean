import Kernels.HopperMatmul.SourceEventFrameOutputProof
import Common.PTX.ComponentConsistency
import Common.PTX.AsyncIssueIncomingRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem graph_source_event_frame (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (event : Event SymbolicByte)
    (found : (w.graph e).event? id=some event) : SourceEventFrame event:=by
  exact observed_source_event_frame p profile initial e complete event
    (List.mem_iff_getElem?.mpr ⟨id,found⟩)

theorem graph_source_event_ownership (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).eventOwnership:=by
  intro id event found
  exact (graph_source_event_frame p profile initial e complete w id event found).1

theorem graph_source_no_placement (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) : (w.graph e).placementRead? id=none:=by
  cases here : (w.graph e).event? id with
  | none=>simp [ExecutionGraph.placementRead?,here]
  | some event=>
    have absent:=(graph_source_event_frame p profile initial e complete w id event here).2.1
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;>
      simp_all [ExecutionGraph.placementRead?,SourceUnusedProtocolKindsAbsent]

theorem graph_source_no_shuffle (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) : (w.graph e).shuffle? id=none:=by
  cases here : (w.graph e).event? id with
  | none=>simp [ExecutionGraph.shuffle?,here]
  | some event=>
    have absent:=(graph_source_event_frame p profile initial e complete w id event here).2.1
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;>
      simp_all [ExecutionGraph.shuffle?,Event.shuffle?, SourceUnusedProtocolKindsAbsent]

theorem graph_source_no_mma (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) : (w.graph e).mma16816? id=none:=by
  cases here : (w.graph e).event? id with
  | none=>simp [ExecutionGraph.mma16816?,here]
  | some event=>
    have absent:=(graph_source_event_frame p profile initial e complete w id event here).2.1
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;>
      simp_all [ExecutionGraph.mma16816?,SourceUnusedProtocolKindsAbsent]

theorem graph_source_no_ldmatrix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) : (w.graph e).ldMatrix? id=none:=by
  cases here : (w.graph e).event? id with
  | none=>simp [ExecutionGraph.ldMatrix?,here]
  | some event=>
    have absent:=(graph_source_event_frame p profile initial e complete w id event here).2.1
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;>
      simp_all [ExecutionGraph.ldMatrix?,SourceUnusedProtocolKindsAbsent]

theorem graph_source_placement_rules (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).PlacementRules (geometry p).threads w.hardware:=by
  exact ExecutionGraph.placement_rules_of_no_reads _ _ _
    (graph_source_no_placement p profile initial e complete w)

theorem graph_source_proxy_fence_forms (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (fence : ProxyFence)
    (found : (w.graph e).proxyFence? id=some (point,fence)) : fence.supportedFor point.thread:=by
  unfold ExecutionGraph.proxyFence? at found
  cases here : (w.graph e).event? id with
  | none=>simp [here] at found
  | some event=>
    have supported:=(graph_source_event_frame p profile initial e complete w id event here).2.2
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all

theorem graph_source_shuffle_rules (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).ShuffleRules (geometry p) w.shuffles:=by
  have absent:=graph_source_no_shuffle p profile initial e complete w
  constructor <;> intros <;> simp_all only [absent,reduceCtorEq]

theorem graph_source_mma_rules (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).Mma16816Protocol (geometry p) w.mma:=by
  have absent:=graph_source_no_mma p profile initial e complete w
  constructor <;> intros <;> simp_all only [absent,reduceCtorEq]

theorem graph_source_ldmatrix_rules (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).LdMatrixProtocol (geometry p) w.ldMatrix:=by
  have absent:=graph_source_no_ldmatrix p profile initial e complete w
  constructor <;> intros <;> simp_all only [absent,reduceCtorEq]

theorem graph_source_no_copy_mbarrier_issue (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : (w.graph e).asyncIssue? id=some (point,record)) (address : ByteAddress) (increment : Bool) :
    record.completion≠.copyMBarrier address increment:=by
  intro family
  have here:=(w.graph e).event_of_async_issue id point record found
  have absent:=(graph_source_event_frame p profile initial e complete w id _ here).2.1
  simp [SourceUnusedProtocolKindsAbsent,family] at absent

#print axioms graph_source_event_frame
#print axioms graph_source_event_ownership
#print axioms graph_source_no_placement
#print axioms graph_source_no_shuffle
#print axioms graph_source_no_mma
#print axioms graph_source_no_ldmatrix
#print axioms graph_source_placement_rules
#print axioms graph_source_proxy_fence_forms
#print axioms graph_source_shuffle_rules
#print axioms graph_source_mma_rules
#print axioms graph_source_ldmatrix_rules
#print axioms graph_source_no_copy_mbarrier_issue
end HopperMatmul
