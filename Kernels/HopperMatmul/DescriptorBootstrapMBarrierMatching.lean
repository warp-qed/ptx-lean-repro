import Kernels.HopperMatmul.DescriptorBootstrapMBarrierSiteIdentityProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

noncomputable def diagnosticBarrierHistory (graph : ExecutionGraph SymbolicByte) (stage : Fin 2) : List Nat:=
  (List.finRange 132).map (fun site=>graph.indexOfEvent (diagnosticBarrierSiteEvent stage site))

/-- A concrete candidate serialization of the TWO opaque atomic objects.
The ordinary execution graph and all memory relations remain unchanged.
Protocol satisfaction is proved separately, not asserted by this definition. -/
noncomputable def diagnosticMBarrierMatching (graph : ExecutionGraph SymbolicByte) : MBarrierMatching:=
  { history:=fun object=>if object=stageObject 0 then diagnosticBarrierHistory graph 0
      else if object=stageObject 1 then diagnosticBarrierHistory graph 1 else []
    state:=fun object index=>if object=stageObject 0 ∨ object=stageObject 1
      then diagnosticBarrierLife index else MBarrierLife.initial
    selectedPhase:=fun _=>0 }

theorem diagnosticMBarrierMatching_history (graph : ExecutionGraph SymbolicByte) (stage : Fin 2) :
    (diagnosticMBarrierMatching graph).history (stageObject stage)=diagnosticBarrierHistory graph stage:=by
  fin_cases stage <;> simp [diagnosticMBarrierMatching,stageObject,barrierOffset]

theorem diagnosticMBarrierMatching_state (graph : ExecutionGraph SymbolicByte) (stage : Fin 2) (index : Nat) :
    (diagnosticMBarrierMatching graph).state (stageObject stage) index=diagnosticBarrierLife index:=by
  fin_cases stage <;> simp [diagnosticMBarrierMatching]

theorem diagnosticMBarrierMatching_initial (graph : ExecutionGraph SymbolicByte) (object : PhysicalByte) :
    (diagnosticMBarrierMatching graph).state object 0=MBarrierLife.initial:=by
  simp only [diagnosticMBarrierMatching]
  split <;> rfl

theorem diagnosticBarrierHistory_position (graph : ExecutionGraph SymbolicByte) (stage : Fin 2) (site : Fin 132) :
    ExecutionGraph.mbarrierPosition (diagnosticMBarrierMatching graph) (stageObject stage) site.val
      (graph.indexOfEvent (diagnosticBarrierSiteEvent stage site)):=by
  simp [ExecutionGraph.mbarrierPosition,diagnosticMBarrierMatching_history,diagnosticBarrierHistory]

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem investigation_site_event_present (stage : Fin 2) (site : Fin 132) :
    diagnosticBarrierSiteEvent stage site∈(diagnosticGraph e).events:=by
  change diagnosticBarrierSiteEvent stage site∈e.events
  apply ((mem_mbarrierEvents e.events _).mp ?_).1
  rw [investigation_observed_mbarrier_events profile initial a b pre answers two tail e same]
  exact diagnosticBarrierSiteEvent_in_inventory stage site

theorem investigation_site_event_index (stage : Fin 2) (site : Fin 132) :
    (diagnosticGraph e).event? ((diagnosticGraph e).indexOfEvent (diagnosticBarrierSiteEvent stage site))=
      some (diagnosticBarrierSiteEvent stage site):=
  (diagnosticGraph e).eventAt_indexOfEvent _ (investigation_site_event_present profile initial a b pre answers two tail e same stage site)

theorem investigation_history_unique (object : PhysicalByte) :
    ((diagnosticMBarrierMatching (diagnosticGraph e)).history object).Nodup:=by
  have each (stage : Fin 2) : (diagnosticBarrierHistory (diagnosticGraph e) stage).Nodup:=by
    apply (List.nodup_finRange 132).map
    intro first last equal
    change (diagnosticGraph e).indexOfEvent (diagnosticBarrierSiteEvent stage first)=
      (diagnosticGraph e).indexOfEvent (diagnosticBarrierSiteEvent stage last) at equal
    have firstHere:=investigation_site_event_index profile initial a b pre answers two tail e same stage first
    have lastHere:=investigation_site_event_index profile initial a b pre answers two tail e same stage last
    rw [equal] at firstHere
    exact diagnosticBarrierSiteEvent_site_injective stage (Option.some.inj (firstHere.symm.trans lastHere))
  simp only [diagnosticMBarrierMatching]
  split_ifs <;> first | exact each _ | exact List.nodup_nil

end Actual
#print axioms diagnosticMBarrierMatching_history
#print axioms diagnosticMBarrierMatching_state
#print axioms diagnosticMBarrierMatching_initial
#print axioms diagnosticBarrierHistory_position
#print axioms investigation_site_event_present
#print axioms investigation_site_event_index
#print axioms investigation_history_unique
end HopperMatmul.DescriptorBootstrap
