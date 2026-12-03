import Kernels.AmpereTiledMatmul.BootstrapEventSequence
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

theorem before_stores_events (cta : Fin 2) (lane : Fin 32) :
    (beforeStores cta lane).events=parameterSequence cta lane++
      (if cta.val=0 then [] else activeSequence lane) := by
  fin_cases cta
  · have f:=(output_address_frame params (thread 0 lane) params.n (inputs 0).c
      (guarded 0 lane) 14 (by decide)).2.2.2.2
    change (outputAddressPrefix params (thread 0 lane) params.n (inputs 0).c
      (guarded 0 lane) 14).events=parameterSequence 0 lane
    rw [f,guarded_events,start_events]
  · have f:=(output_address_frame params (thread 1 lane) params.n (inputs 1).c
      (outputEntry lane) 14 (by decide)).2.2.2.2
    have g : (outputEntry lane).events=(cycleEnd lane).events :=
      (loop_guard_control (cycleEnd lane) 16 (inputs 1).k).2.2.2.1
    change (outputAddressPrefix params (thread 1 lane) params.n (inputs 1).c
      (outputEntry lane) 14).events=parameterSequence 1 lane++activeSequence lane
    rw [f,g,cycle_end_events]

def storeStart (cta : Fin 2) : Nat := if cta.val=0 then 92 else 107

noncomputable def outputWriteEvent (cta : Fin 2) (lane : Fin 32) (clock : Nat) (i : Fin 4) :
    Event SymbolicByte :=
  ⟨.program ⟨(geometry params).threadId (thread cta lane),clock,0,0⟩,
    .memory ⟨.gpuThread ((geometry params).threadId (thread cta lane)),.store,
      ⟨.weak,none,.generic⟩,none,some (outputStoreAccess cta lane i)⟩⟩

noncomputable def storeSequence (cta : Fin 2) (lane : Fin 32) : Nat → List (Event SymbolicByte)
  | 0=>[]
  | count+1=>
    let previous:=storeSequence cta lane count
    if h : count<4 then previous++[outputWriteEvent cta lane (storeStart cta+count) ⟨count,h⟩]
    else previous

theorem store_result_events (s : MachineState) (cta : Fin 2) (lane : Fin 32) (i : Fin 4) :
    (storeResult s cta lane (outputStoreAccess cta lane i)).events=
      s.events++[outputWriteEvent cta lane s.instruction i] := rfl

theorem store_prefix_events (cta : Fin 2) (lane : Fin 32) (count : Nat) (bound : count≤4) :
    (storePrefix cta lane count).events=
      (beforeStores cta lane).events++storeSequence cta lane count := by
  induction count with
  | zero=>simp only [storePrefix,storeSequence,List.append_nil]
  | succ count ih=>
    have active : count<4 := by omega
    have f:=(store_prefix_frame cta lane count (by omega)).2.2.2.1
    have clock : (storePrefix cta lane count).instruction=storeStart cta+count :=
      f.trans (congrArg (fun n : Nat=>n+count) (before_stores_control cta lane).2.2.2)
    simp only [storePrefix,storeSequence,active,reduceDIte]
    rw [store_result_events,ih (by omega),clock]
    simp only [List.append_assoc]

noncomputable def threadSequence (cta : Fin 2) (lane : Fin 32) : List (Event SymbolicByte) :=
  parameterSequence cta lane++(if cta.val=0 then [] else activeSequence lane)++
    storeSequence cta lane 4++
    [⟨.program ⟨(geometry params).threadId (thread cta lane),storeStart cta+4,0,0⟩,.threadExit⟩]

theorem closed_events (cta : Fin 2) (lane : Fin 32) :
    (closedState cta lane).events=threadSequence cta lane := by
  have f:=(store_prefix_frame cta lane 4 (by decide)).2.2.2.1
  have clock : (storePrefix cta lane 4).instruction=storeStart cta+4 :=
    f.trans (congrArg (fun n : Nat=>n+4) (before_stores_control cta lane).2.2.2)
  simp only [closedState,exitedState]
  rw [store_prefix_events cta lane 4 (by decide),before_stores_events,clock]
  rfl

theorem execution_events (profile : MachineProfile) :
    (execution profile).events=(List.finRange 2).flatMap (fun cta=>
      (List.finRange 32).flatMap (fun lane=>threadSequence cta lane)) := by
  change (geometry params).threadCoords.flatMap
    (fun t : ThreadCoord (geometry params)=>(execution profile).threadEvents t)=_
  rw [thread_coordinates]
  simp only [List.flatMap_assoc,List.flatMap_map,ExecutionCandidate.threadEvents,
    execution_final,closed_events]

theorem graph_events (profile : MachineProfile) :
    (graph profile).events=
      [⟨.boundary params.launch,.boundary .kernelStart⟩]++
      (List.finRange 2).flatMap (fun cta=>
        (List.finRange 32).flatMap (fun lane=>threadSequence cta lane))++
      [⟨.boundary params.launch,.boundary .kernelEnd⟩]++
      (observed profile).observerEvents := by
  change [⟨.boundary params.launch,.boundary .kernelStart⟩]++
    (execution profile).events++[⟨.boundary params.launch,.boundary .kernelEnd⟩]++
    (observed profile).observerEvents=_
  rw [execution_events]

#print axioms before_stores_events
#print axioms store_result_events
#print axioms store_prefix_events
#print axioms closed_events
#print axioms execution_events
#print axioms graph_events
end AmpereTiledMatmul.ParameterDependencyForward
