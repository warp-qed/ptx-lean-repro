import Kernels.HopperMatmul.NoOrdinaryFenceOutputProof
import Common.PTX.ComponentConsistency
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- All actual event origins are covered,including asynchronous effects.
Proxy fences and WGMMA fence controls are retained. -/
theorem observed_ordinary_fence_free (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete) :
    ∀ event∈e.events,OrdinaryFenceFreeEvent event:=by
  intro event member origin semantics scope equal
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observer
  · rw [start] at equal;cases equal
  · obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
    exact complete_thread_ordinary_fence_free p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread) event member origin semantics scope equal
  · rw [finish] at equal;cases equal
  · obtain ⟨site,siteHere,eventEq⟩:=List.mem_map.mp observer
    rw [←eventEq] at equal
    cases equal

theorem graph_no_sc_fence (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) : ¬(w.graph e).isSC id:=by
  rintro ⟨event,here,scope,kind⟩
  have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  apply observed_ordinary_fence_free p profile initial e complete event member event.origin .sc scope
  cases event
  cases kind
  rfl

/-- SC emptiness is derived from the source and original SCStructure;it is
not imposed on the witness or the model. -/
theorem graph_no_sc_edge (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (sc : (w.graph e).SCStructure) (first last : Nat) : ¬(w.graph e).sc first last:=by
  intro edge
  exact graph_no_sc_fence p profile initial e complete w last (sc.2.1 first last edge).2.1

#print axioms observed_ordinary_fence_free
#print axioms graph_no_sc_fence
#print axioms graph_no_sc_edge
end HopperMatmul
