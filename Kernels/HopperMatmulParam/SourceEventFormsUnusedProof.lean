import Kernels.HopperMatmulParam.SourceEventFormsGraphProof
import Common.PTX.MemoryModel.ComponentConsistency
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem graph_source_shuffle_none
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) :
    (w.graph e).shuffle? id = none := by
  unfold ExecutionGraph.shuffle?
  cases found : (w.graph e).event? id with
  | none => rfl
  | some event =>
    have form := graph_source_event_form p profile initial a b pre e complete w id event found
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm,Event.shuffle?]

theorem graph_source_async_completion
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : (w.graph e).asyncIssue? id = some (point,record)) :
    record.completion = .group .bulkCopy ∨ record.completion = .group .wgmma ∨
      ∃ address bytes,record.completion = .mbarrier address bytes := by
  unfold ExecutionGraph.asyncIssue? at found
  cases here : (w.graph e).event? id with
  | none => simp [here] at found
  | some event =>
    have form := graph_source_event_form p profile initial a b pre e complete w id event here
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm]

theorem graph_source_no_copy_mbarrier_issue
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : (w.graph e).asyncIssue? id = some (point,record)) (address : ByteAddress) (increment : Bool) :
    record.completion ≠ .copyMBarrier address increment := by
  have forms := graph_source_async_completion p profile initial a b pre e complete w id point record found
  rcases forms with bulk | wgmma | ⟨barrier,bytes,mbarrier⟩ <;> simp_all

theorem graph_source_proxy_fence_forms
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (fence : ProxyFence)
    (found : (w.graph e).proxyFence? id = some (point,fence)) :
    fence.supportedFor point.thread := by
  unfold ExecutionGraph.proxyFence? at found
  cases here : (w.graph e).event? id with
  | none => simp [here] at found
  | some event =>
    have form := graph_source_event_form p profile initial a b pre e complete w id event here
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm]

theorem graph_source_placement_rules
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) :
    (w.graph e).PlacementRules (geometry p).threads w.hardware :=
  ExecutionGraph.placement_rules_of_no_reads _ _ _
    (graph_source_placement_none p profile initial a b pre e complete w)

theorem graph_source_mma_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (matching : Mma16816Matching) :
    (w.graph e).Mma16816Protocol (geometry p) matching := by
  have absent : ∀ id,(w.graph e).mma16816? id = none :=
    graph_source_mma_none p profile initial a b pre e complete w
  constructor <;> intros <;> simp_all [absent]

theorem graph_source_ldmatrix_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (matching : LdMatrixMatching) :
    (w.graph e).LdMatrixProtocol (geometry p) matching := by
  have absent : ∀ id,(w.graph e).ldMatrix? id = none :=
    graph_source_ldmatrix_none p profile initial a b pre e complete w
  constructor <;> intros <;> simp_all [absent]

theorem graph_source_shuffle_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (matching : ShuffleMatching) :
    (w.graph e).ShuffleRules (geometry p) matching := by
  have absent : ∀ id,(w.graph e).shuffle? id = none :=
    graph_source_shuffle_none p profile initial a b pre e complete w
  constructor <;> intros <;> simp_all [absent]

#print axioms graph_source_no_copy_mbarrier_issue
#print axioms graph_source_proxy_fence_forms
#print axioms graph_source_placement_rules
#print axioms graph_source_mma_protocol
#print axioms graph_source_ldmatrix_protocol
#print axioms graph_source_shuffle_protocol
end HopperMatmulParam
