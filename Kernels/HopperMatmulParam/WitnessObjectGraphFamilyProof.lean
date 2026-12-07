import Kernels.HopperMatmulParam.WitnessObjectFamilyProof
import Kernels.HopperMatmulParam.GraphSourceIdentityProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_graph_object_event_family
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (record : MBarrierRecord)
    (found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record) :
    ∃ event, (w.graph (matrixObserved p profile initial a b pre)).event? id = some event ∧
      event.kind = .mbarrier record ∧ MatrixObjectEvent p profile initial a b pre event := by
  let e := matrixObserved p profile initial a b pre
  change (w.graph e).mbarrier? id = some record at found
  have actual : ∃ event, (w.graph e).event? id = some event ∧ event.kind = .mbarrier record := by
    cases here : (w.graph e).event? id with
    | none => simp [ExecutionGraph.mbarrier?,here] at found
    | some event =>
      refine ⟨event,rfl,?_⟩
      cases kind : event.kind <;> simp_all [ExecutionGraph.mbarrier?]
  obtain ⟨event,here,kind⟩ := actual
  have observed : event ∈ e.events := List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw : event ∈ e.execution.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at observed
    rcases observed with ((start | raw) | finish) | observer
    · have kinds := congrArg Event.kind start
      rw [kind] at kinds
      cases kinds
    · exact raw
    · have kinds := congrArg Event.kind finish
      rw [kind] at kinds
      cases kinds
    · obtain ⟨site,siteHere,eventEq⟩ := List.mem_map.mp observer
      have kinds := congrArg Event.kind eventEq
      rw [kind] at kinds
      cases kinds
  obtain ⟨thread,member⟩ := (e.execution.event_mem event).mp raw
  have objectMember : event ∈ objectEvents (e.execution.finalState thread).events :=
    List.mem_filterMap.mpr ⟨event,member,by simp [objectEvent?,kind]⟩
  exact ⟨event,here,kind,matrix_thread_object_event_family p profile initial a b pre thread event objectMember⟩

theorem matrix_family_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (event : Event SymbolicByte) (family : MatrixObjectEvent p profile initial a b pre event) :
    event ∈ (matrixObserved p profile initial a b pre).events := by
  cases family with
  | «initialize» stage => exact matrix_initializer_event_mem p profile initial a b pre stage
  | arrive tile => exact matrix_tile_arrival_event_mem p profile initial a b pre tile
  | completeCopy tile role => exact matrix_tile_copy_event_mem p profile initial a b pre tile role
  | wait thread tile => exact matrix_wait_event_mem p profile initial a b pre thread tile

theorem matrix_program_event_id_unique
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (event : Event SymbolicByte) (point : ProgramPoint)
    (here : (w.graph (matrixObserved p profile initial a b pre)).event? id = some event)
    (origin : event.origin = .program point) :
    id = matrixEventId p profile initial a b pre event := by
  have member : event ∈ (matrixObserved p profile initial a b pre).events :=
    List.mem_iff_getElem?.mpr ⟨id,here⟩
  have selected := matrix_event_id_here p profile initial a b pre event member w
  apply graph_source_unique_program_points p profile initial a b pre
    (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre) w
    id (matrixEventId p profile initial a b pre event) point
  · simp [ExecutionGraph.programPoint,here,Event.programPoint,origin,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,selected,Event.programPoint,origin,EventOrigin.programPoint]

theorem matrix_family_event_id_unique
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (event : Event SymbolicByte)
    (here : (w.graph (matrixObserved p profile initial a b pre)).event? id = some event)
    (family : MatrixObjectEvent p profile initial a b pre event) :
    id = matrixEventId p profile initial a b pre event := by
  cases family with
  | «initialize» stage => exact matrix_program_event_id_unique p profile initial a b pre w id _ _ here rfl
  | arrive tile =>
    exact matrix_program_event_id_unique p profile initial a b pre w id _ _ here
      (matrix_tile_arrival_origin p profile initial a b pre tile)
  | wait thread tile => exact matrix_program_event_id_unique p profile initial a b pre w id _ _ here rfl
  | completeCopy tile role =>
    have selected := matrix_event_id_here p profile initial a b pre _
      (matrix_tile_copy_event_mem p profile initial a b pre tile role) w
    exact graph_source_unique_async_origins p profile initial a b pre
      (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre) w
      id (matrixEventId p profile initial a b pre _) _ _ _ _ _ _ here selected
      (matrix_tile_copy_origin p profile initial a b pre tile role)
      (matrix_tile_copy_origin p profile initial a b pre tile role)

#print axioms matrix_graph_object_event_family
#print axioms matrix_family_event_id_unique
end HopperMatmulParam.Witness
