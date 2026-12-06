import Kernels.HopperMatmul.DescriptorBootstrapMBarrierMatching
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem diagnosticHistory_position_data (graph : ExecutionGraph SymbolicByte)
    (object : PhysicalByte) (index id : Nat)
    (position : ExecutionGraph.mbarrierPosition (diagnosticMBarrierMatching graph) object index id) :
    ∃ stage : Fin 2,∃ site : Fin 132,object=stageObject stage ∧ index=site.val ∧
      id=graph.indexOfEvent (diagnosticBarrierSiteEvent stage site):=by
  have atHistory (stage : Fin 2) (foundAt : (diagnosticBarrierHistory graph stage)[index]?=some id) :
      ∃ site : Fin 132,index=site.val ∧ id=graph.indexOfEvent (diagnosticBarrierSiteEvent stage site):=by
    have bound:= (List.getElem?_eq_some_iff.mp foundAt).1
    have small : index<132:=by simpa [diagnosticBarrierHistory] using bound
    let site : Fin 132:=⟨index,small⟩
    have lookup:=diagnosticBarrierHistory_position graph stage site
    rw [ExecutionGraph.mbarrierPosition,diagnosticMBarrierMatching_history] at lookup
    exact ⟨site,rfl,Option.some.inj (foundAt.symm.trans lookup)⟩
  change (if object=stageObject 0 then diagnosticBarrierHistory graph 0
    else if object=stageObject 1 then diagnosticBarrierHistory graph 1 else [])[index]?=some id at position
  split_ifs at position with zero one
  · obtain ⟨site,indexEq,idEq⟩:=atHistory 0 position
    exact ⟨0,site,zero,indexEq,idEq⟩
  · obtain ⟨site,indexEq,idEq⟩:=atHistory 1 position
    exact ⟨1,site,one,indexEq,idEq⟩
  · simp at position

private theorem event_of_mbarrier_record (graph : ExecutionGraph SymbolicByte) (id : Nat) (record : MBarrierRecord)
    (found : graph.mbarrier? id=some record) :
    ∃ origin,graph.event? id=some ⟨origin,.mbarrier record⟩:=by
  unfold ExecutionGraph.mbarrier? at found
  cases here : graph.event? id with
  | none=>simp [here] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases kind <;> simp_all

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem investigation_site_mbarrier_record (stage : Fin 2) (site : Fin 132) :
    (diagnosticGraph e).mbarrier? ((diagnosticGraph e).indexOfEvent (diagnosticBarrierSiteEvent stage site))=
      some (diagnosticBarrierRecord stage site.val):=by
  have here:=investigation_site_event_index profile initial a b pre answers two tail e same stage site
  simp only [ExecutionGraph.mbarrier?,here,diagnosticBarrierSiteEvent_kind]

theorem investigation_history_entries (object : PhysicalByte) (index id : Nat)
    (position : ExecutionGraph.mbarrierPosition (diagnosticMBarrierMatching (diagnosticGraph e)) object index id) :
    ∃ record,(diagnosticGraph e).mbarrier? id=some record ∧
      (diagnosticGraph e).layout record.address=some object ∧ record.qualifiersValid:=by
  obtain ⟨stage,site,objectEq,indexEq,idEq⟩:=diagnosticHistory_position_data (diagnosticGraph e) object index id position
  refine ⟨diagnosticBarrierRecord stage site.val,?_,?_,diagnosticBarrierRecord_qualifiers stage site.val⟩
  · rw [idEq]
    exact investigation_site_mbarrier_record profile initial a b pre answers two tail e same stage site
  · rw [objectEq]
    exact diagnosticBarrierRecord_layout stage site.val

theorem investigation_history_covers (id : Nat) (record : MBarrierRecord)
    (found : (diagnosticGraph e).mbarrier? id=some record) :
    ∃ object index,(diagnosticGraph e).layout record.address=some object ∧
      ExecutionGraph.mbarrierPosition (diagnosticMBarrierMatching (diagnosticGraph e)) object index id:=by
  obtain ⟨origin,here⟩:=event_of_mbarrier_record (diagnosticGraph e) id record found
  let event : Event SymbolicByte:=⟨origin,.mbarrier record⟩
  have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have projected : event∈mbarrierEvents e.events:=(mem_mbarrierEvents e.events event).mpr ⟨member,record,rfl⟩
  rw [investigation_observed_mbarrier_events profile initial a b pre answers two tail e same] at projected
  obtain ⟨stage,site,eventEq⟩:=diagnosticMBarrierInventory_has_site event projected
  have kind : EventKind.mbarrier record=EventKind.mbarrier (diagnosticBarrierRecord stage site.val):=
    (congrArg Event.kind eventEq).trans (diagnosticBarrierSiteEvent_kind stage site)
  have recordEq:=EventKind.mbarrier.inj kind
  have actualHere : (diagnosticGraph e).event? id=some (diagnosticBarrierSiteEvent stage site):=by
    simpa only [←eventEq] using here
  have selectedHere:=investigation_site_event_index profile initial a b pre answers two tail e same stage site
  have nodup : (mbarrierEvents (diagnosticGraph e).events).Nodup:=by
    change (mbarrierEvents e.events).Nodup
    rw [investigation_observed_mbarrier_events profile initial a b pre answers two tail e same]
    exact diagnosticMBarrierInventory_nodup
  have idEq:=(diagnosticGraph e).mbarrier_event_unique_of_projection_nodup nodup id _
    (diagnosticBarrierSiteEvent stage site) (diagnosticBarrierRecord stage site.val) actualHere selectedHere (diagnosticBarrierSiteEvent_kind stage site)
  refine ⟨stageObject stage,site.val,?_,?_⟩
  · rw [recordEq]
    exact diagnosticBarrierRecord_layout stage site.val
  · rw [idEq]
    exact diagnosticBarrierHistory_position (diagnosticGraph e) stage site

theorem investigation_history_transition (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition (diagnosticMBarrierMatching (diagnosticGraph e)) object index id)
    (found : (diagnosticGraph e).mbarrier? id=some record) :
    ((diagnosticMBarrierMatching (diagnosticGraph e)).state object index).apply
      ((diagnosticMBarrierMatching (diagnosticGraph e)).selectedPhase id) record.operation=
      .ok ((diagnosticMBarrierMatching (diagnosticGraph e)).state object (index+1)):=by
  obtain ⟨stage,site,objectEq,indexEq,idEq⟩:=diagnosticHistory_position_data (diagnosticGraph e) object index id position
  have selected:=investigation_site_mbarrier_record profile initial a b pre answers two tail e same stage site
  rw [idEq] at found
  have recordEq:=Option.some.inj (found.symm.trans selected)
  rw [recordEq,objectEq,indexEq,diagnosticMBarrierMatching_state,diagnosticMBarrierMatching_state]
  exact diagnosticBarrierLife_transition site.val
end Actual

#print axioms diagnosticHistory_position_data
#print axioms investigation_site_mbarrier_record
#print axioms investigation_history_entries
#print axioms investigation_history_covers
#print axioms investigation_history_transition
end HopperMatmul.DescriptorBootstrap
