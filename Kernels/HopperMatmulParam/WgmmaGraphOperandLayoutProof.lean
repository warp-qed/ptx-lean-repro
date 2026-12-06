import Kernels.HopperMatmulParam.WgmmaRecordOperandsProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Demand-driven generalization of the actual loop's event-property proof. -/
theorem LoopTrace.issue_property_from_compute
    {P : WgmmaIssueProperty} {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final)
    (computeProperty : ∀ counter state (snapshot : ComputeSnapshot p initial thread O counter state),
      P ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
        multiplySpec.n (snapshot.data.record (descriptorPrefix counter snapshot.waited 5))) :
    WgmmaPropertyState P entry → WgmmaPropertyState P final := by
  induction trace with
  | finish snapshot exit=>
    intro property
    exact snapshot.issue_property property (computeProperty _ _ snapshot.computed)
  | advance snapshot again tail ih=>
    intro property
    exact ih (snapshot.issue_property property (computeProperty _ _ snapshot.computed))

theorem RawExecutionSnapshot.issue_property_from_compute
    {P : WgmmaIssueProperty} {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (computeProperty : ∀ counter state (computed : ComputeSnapshot p initial thread O counter state),
      P ⟨(geometry p).threadId thread,(descriptorPrefix counter computed.waited 5).instruction,0,0⟩
        multiplySpec.n (computed.data.record (descriptorPrefix counter computed.waited 5))) :
    WgmmaPropertyState P snapshot.output.final := by
  have fixed:=actual_fixed_entry p profile initial matrixA matrixB pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameterProperty : WgmmaPropertyState P (runState p profile initial thread O 4):=by
    rw [fixed];exact fixed_entry_issue_property p thread
  have entryProperty:=issue_property_prefill_entry p thread _ parameterProperty
  have prefillProperty:=issue_property_prefill snapshot.entry.prefillData entryProperty
  have readyProperty:=issue_property_loop_ready p thread _ prefillProperty
  have loopProperty:=snapshot.loopTrace.issue_property_from_compute computeProperty readyProperty
  have addressProperty:=issue_property_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopProperty
  exact issue_property_exit p thread snapshot.output.written (snapshot.output.trace.issue_property addressProperty)

def operandLayoutProperty : WgmmaIssueProperty := fun _ _ record=>
  ∃ stage : Fin 2,record.aStorage=.shared (tileDescriptor (aBufferStart stage)) false ∧
    record.bDescriptor=tileDescriptor (bBufferStart stage) ∧ record.format=.f16 ∧
    record.transposeB=false ∧ record.accumulate=true ∧ record.negateA=false ∧ record.negateB=false

theorem compute_operand_layout_property {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) :
    operandLayoutProperty
      ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      multiplySpec.n (snapshot.data.record (descriptorPrefix counter snapshot.waited 5)) := by
  obtain ⟨ha,hb,hf,ht,hacc⟩:=snapshot.record_layout
  exact ⟨stageIndex counter,ha,hb,hf,ht,hacc,rfl,rfl⟩

theorem graph_wgmma_operand_layout
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (operation : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩)) :
    operandLayoutProperty point n record := by
  let event : Event SymbolicByte:=⟨.program point,.wgmmaIssue n record⟩
  have eventHere:=(w.graph e).event_of_wgmma_issue operation point n record found
  have observed : event∈e.events := List.mem_iff_getElem?.mpr ⟨operation,eventHere⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  have property:=snapshot.issue_property_from_compute matrixA matrixB pre (complete thread)
    (fun counter state computed=>compute_operand_layout_property computed)
  change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events at member
  rw [snapshot.completedRun] at member
  exact property event member point n record rfl

#print axioms LoopTrace.issue_property_from_compute
#print axioms RawExecutionSnapshot.issue_property_from_compute
#print axioms compute_operand_layout_property
#print axioms graph_wgmma_operand_layout
end HopperMatmulParam
