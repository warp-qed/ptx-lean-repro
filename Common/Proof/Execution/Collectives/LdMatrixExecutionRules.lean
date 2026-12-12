import Common.PTX.MemoryModel.Consistency
import Common.Proof.Execution.Trace.RunEventRules
import Common.Proof.Execution.Trace.RunRules
import Common.Proof.Execution.Collectives.LdMatrixDataRules

namespace PTX.Model.MachineState

/-- The SAME actual data record emitted by a completed source execution is
present in its unified graph. This does not choose alternative data, a new
matching witness or expected collective answers. -/
theorem completed_run_ldMatrix_event {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (supported : checkFoundationProgram kernel.program=.ok ()) (complete : e.execution.Complete)
    (thread : ThreadCoord kernel.geometry) (index : Nat) (s next : MachineState)
    (spec : LdMatrixInstruction) (data : LdMatrixData spec)
    (valid : data.Valid s next kernel.geometry thread kernel.memory (e.execution.oracle thread))
    (run : MachineState.run kernel.program kernel.geometry thread kernel.profile kernel.memory
      (e.execution.oracle thread) index=s)
    (running : s.status=.running)
    (fetch : kernel.program[s.pc]?=some ⟨none,.ldMatrix spec⟩)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ id,(e.toGraph rf co sc).ldMatrix? id=
      some (⟨kernel.geometry.threadId thread,s.instruction,0,0⟩,data.record s) := by
  let event : Event SymbolicByte:=data.controlEvent s kernel.geometry thread
  have eval:=evalLdMatrix_of_data s next kernel.geometry thread kernel.memory
    (e.execution.oracle thread) spec data valid
  have runNext:=run_step_of_eval kernel.program kernel.geometry thread kernel.profile kernel.memory
    (e.execution.oracle thread) index s next (.ldMatrix spec) run running fetch eval
  have bound:=running_index_before_exit kernel.program kernel.geometry thread kernel.profile kernel.memory
    (e.execution.oracle thread) (e.execution.steps thread) index (complete thread) (by rw [run];exact running)
  have early : event∈(MachineState.run kernel.program kernel.geometry thread kernel.profile kernel.memory
      (e.execution.oracle thread) (index+1)).events := by
    rw [runNext,valid.nextState]
    exact data.control_mem s kernel.geometry thread
  have final:=run_event_mem_of_le kernel.program kernel.geometry thread kernel.profile kernel.memory
    (e.execution.oracle thread) supported (index+1) (e.execution.steps thread) (by omega) event early
  have raw : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,final⟩
  have observed : event∈e.events:=by
    simp only [ObservedExecution.events,List.mem_append]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,found⟩:=List.mem_iff_getElem?.mp observed
  refine ⟨id,?_⟩
  have here : (e.toGraph rf co sc).event? id=some event:=found
  simp only [ExecutionGraph.ldMatrix?,here,event,LdMatrixData.controlEvent]

#print axioms completed_run_ldMatrix_event
end PTX.Model.MachineState
