import Kernels.HopperMatmulParam.WgmmaPropertyOutputProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem RawExecutionSnapshot.register_safety_property
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread (e.execution.oracle thread) (e.execution.steps thread)) :
    WgmmaPropertyState (registerSafetyProperty e w) snapshot.output.final := by
  have fixed:=actual_fixed_entry p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
  change runState p profile initial thread (e.execution.oracle thread) 4=fixedEntry p thread at fixed
  have parameterProperty : WgmmaPropertyState (registerSafetyProperty e w)
      (runState p profile initial thread (e.execution.oracle thread) 4):=by
    rw [fixed];exact fixed_entry_issue_property p thread
  have entryProperty:=issue_property_prefill_entry p thread _ parameterProperty
  have prefillProperty:=issue_property_prefill snapshot.entry.prefillData entryProperty
  have readyProperty:=issue_property_loop_ready p thread _ prefillProperty
  have loopProperty:=snapshot.loopTrace.register_safety_property p profile initial matrixA matrixB pre e w constraints admitted complete
    thread snapshot.entry snapshot.entry.readyPC snapshot.entry.readyRunning (Nat.le_refl _) readyProperty
  have addressProperty:=issue_property_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopProperty
  have writtenProperty:=snapshot.output.trace.issue_property addressProperty
  exact issue_property_exit p thread snapshot.output.written writtenProperty

/-- Every actual WGMMA event, from any launched thread, satisfies the unchanged
register protocol in the same graph and fixed witness. -/
theorem graph_wgmma_register_safe
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (operation : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩)) :
    (w.graph e).wgmmaRegisterSafe e.execution operation point record := by
  let event : Event SymbolicByte:=⟨.program point,.wgmmaIssue n record⟩
  have eventHere:=(w.graph e).event_of_wgmma_issue operation point n record found
  have observed : event∈e.events := List.mem_iff_getElem?.mpr ⟨operation,eventHere⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  have property:=snapshot.register_safety_property p profile initial matrixA matrixB pre e w constraints admitted complete thread
  change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events at member
  rw [snapshot.completedRun] at member
  exact property event member point n record rfl operation found

theorem graph_wgmma_group_register_safe
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (operation : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n) (group : WgmmaGroup n)
    (matched : (w.graph e).validWgmmaGroup w.wgmma operation point record group) :
    (w.graph e).wgmmaGroupRegisterSafe e.execution group := by
  intro lane
  exact graph_wgmma_register_safe p profile initial matrixA matrixB pre e w constraints admitted complete
    (group.id lane) (group.point lane) n (group.record lane) (matched lane).1

#print axioms RawExecutionSnapshot.register_safety_property
#print axioms graph_wgmma_register_safe
#print axioms graph_wgmma_group_register_safe
end HopperMatmulParam
