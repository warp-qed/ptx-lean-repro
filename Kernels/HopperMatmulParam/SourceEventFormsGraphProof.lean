import Kernels.HopperMatmulParam.SourceEventFormsOutputProof
import Kernels.HopperMatmulParam.WitnessObservedExecutionProof
import Common.PTX.Semantics.SpecialRegisters
import Common.PTX.MemoryModel.Protocols.MmaProtocol
import Common.PTX.MemoryModel.Protocols.LdMatrixProtocol
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem observed_source_event_form
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (event : Event SymbolicByte) (member : event ∈ e.events) :
    SourceEventForm event := by
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((rfl | raw) | rfl) | observer
  · trivial
  · obtain ⟨thread,here⟩ := (e.execution.event_mem event).mp raw
    exact complete_thread_source_forms p profile initial a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread) event here
  · trivial
  · obtain ⟨site,siteHere,rfl⟩ := List.mem_map.mp observer
    exact Or.inl rfl

theorem graph_source_event_form
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (event : Event SymbolicByte)
    (found : (w.graph e).event? id = some event) : SourceEventForm event :=
  observed_source_event_form p profile initial a b pre e complete event
    (List.mem_iff_getElem?.mpr ⟨id,found⟩)

theorem graph_source_placement_none
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) :
    (w.graph e).placementRead? id = none := by
  unfold ExecutionGraph.placementRead?
  cases found : (w.graph e).event? id with
  | none => rfl
  | some event =>
    have form := graph_source_event_form p profile initial a b pre e complete w id event found
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm]

theorem graph_source_mma_none
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) :
    (w.graph e).mma16816? id = none := by
  unfold ExecutionGraph.mma16816?
  cases found : (w.graph e).event? id with
  | none => rfl
  | some event =>
    have form := graph_source_event_form p profile initial a b pre e complete w id event found
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm]

theorem graph_source_ldmatrix_none
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) :
    (w.graph e).ldMatrix? id = none := by
  unfold ExecutionGraph.ldMatrix?
  cases found : (w.graph e).event? id with
  | none => rfl
  | some event =>
    have form := graph_source_event_form p profile initial a b pre e complete w id event found
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [SourceEventForm]


theorem graph_source_no_sc
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) : ¬ (w.graph e).isSC id := by
  rintro ⟨event,found,scope,kind⟩
  have form := graph_source_event_form p profile initial a b pre e complete w id event found
  simpa [SourceEventForm,kind] using form

#print axioms observed_source_event_form
#print axioms graph_source_placement_none
#print axioms graph_source_mma_none
#print axioms graph_source_ldmatrix_none
#print axioms graph_source_no_sc
end HopperMatmulParam
