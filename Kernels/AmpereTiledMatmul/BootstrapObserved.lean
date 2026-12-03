import Kernels.AmpereTiledMatmul.BootstrapEventInventory
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

noncomputable def observed (profile : MachineProfile) : ObservedExecution (kernel params profile initial) :=
  ⟨execution profile,observationDomain params initial a b original_pre,fun _=>.bits 0⟩

noncomputable def graph (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  (observed profile).toGraph (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)

theorem observed_complete (profile : MachineProfile) : (observed profile).execution.Complete :=
  execution_complete profile

theorem observed_fault_free (profile : MachineProfile) : (observed profile).execution.FaultFree :=
  ExecutionCandidate.complete_faultFree _ (observed_complete profile)

theorem thread_coordinates :
    (geometry params).threadCoords=(List.finRange 2).flatMap (fun cta=>
      (List.finRange 32).map (fun lane=>thread cta lane)) := rfl

theorem lane_events_length (cta : Fin 2) :
    ((List.finRange 32).flatMap (fun lane=>(closedState cta lane).events)).length=
      32*(if cta.val=0 then 12 else 39) := by
  rw [List.length_flatMap]
  have lengths : (fun lane : Fin 32=>(closedState cta lane).events.length)=
      (fun _ : Fin 32=>if cta.val=0 then 12 else 39) :=
    funext (closed_event_length cta)
  rw [lengths]
  rw [List.map_const',List.length_finRange,List.sum_replicate_nat]

theorem execution_event_length (profile : MachineProfile) :
    (execution profile).events.length=1632 := by
  change ((geometry params).threadCoords.flatMap
    (fun t : ThreadCoord (geometry params)=>(execution profile).threadEvents t)).length=1632
  rw [thread_coordinates]
  simp only [List.flatMap_assoc,List.flatMap_map,Function.comp_def,
    ExecutionCandidate.threadEvents,execution_final]
  rw [List.length_flatMap]
  simp only [lane_events_length]
  rfl

theorem observation_sites_length (p : Params) :
    (observationSites p).length=2*p.elements .a+2*p.elements .b+4*p.elements .c := by
  simp only [observationSites,List.length_map,observationPairs,List.flatMap_cons,
    List.flatMap_nil,List.length_append,List.length_nil,Nat.add_zero,
    List.length_finRange]
  simp only [Buffer.bytes]
  omega

theorem observation_domain_length :
    (observationDomain params initial a b original_pre).sites.length=2304 := by
  change (observationSites params).length=2304
  rw [observation_sites_length]
  rfl

theorem observed_event_length (profile : MachineProfile) :
    (observed profile).events.length=3938 := by
  simp only [ObservedExecution.events,List.length_append,List.length_singleton]
  have raw:=execution_event_length profile
  have obs : (observed profile).observerEvents.length=2304 := by
    simp only [ObservedExecution.observerEvents,List.length_map]
    exact observation_domain_length
  change 1+(execution profile).events.length+1+(observed profile).observerEvents.length=3938
  rw [raw,obs]

theorem graph_event_length (profile : MachineProfile) : (graph profile).events.length=3938 :=
  observed_event_length profile

#print axioms observed_complete
#print axioms observed_fault_free
#print axioms thread_coordinates
#print axioms lane_events_length
#print axioms execution_event_length
#print axioms observation_sites_length
#print axioms observation_domain_length
#print axioms observed_event_length
#print axioms graph_event_length
end AmpereTiledMatmul.ParameterDependencyForward
