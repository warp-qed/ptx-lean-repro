import Common.PTX.MemoryModel.Consistency
import Common.Proof.Execution.Trace.RunEventRules
import Common.Proof.Execution.Trace.RunRules
import Common.Proof.Execution.Collectives.MmaDataRules
namespace PTX.Model.MachineState

theorem completed_run_mma_event {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (admitted : KernelAdmitted kernel) (complete : e.execution.Complete)
    (thread : ThreadCoord kernel.geometry) (index : Nat) (s next : MachineState)
    (spec : Mma16816Instruction)
    (run : MachineState.run kernel.program kernel.geometry thread kernel.profile kernel.memory
      (e.execution.oracle thread) index=s)
    (running : s.status=.running)
    (fetch : kernel.program[s.pc]?=some ⟨none,.mma16816 spec⟩)
    (eval : s.evalMma16816 kernel.geometry thread (e.execution.oracle thread) spec=.ok next)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ d : MmaData,d.valid s next kernel.geometry thread (e.execution.oracle thread) spec ∧
      ∃ id,(e.toGraph rf co sc).mma16816? id=
        some (⟨kernel.geometry.threadId thread,s.instruction,0,0⟩,d.record s spec) := by
  obtain ⟨d,hd⟩:=evalMma16816_data_provenance s next kernel.geometry thread (e.execution.oracle thread) spec eval
  let event : Event SymbolicByte :=
    ⟨.program ⟨kernel.geometry.threadId thread,s.instruction,0,0⟩,.mma16816 (d.record s spec)⟩
  have hnext:=run_step_of_eval kernel.program kernel.geometry thread kernel.profile kernel.memory
    (e.execution.oracle thread) index s next (.mma16816 spec) run running fetch eval
  have bound:=running_index_before_exit kernel.program kernel.geometry thread kernel.profile kernel.memory
    (e.execution.oracle thread) (e.execution.steps thread) index (complete thread) (by rw [run];exact running)
  have newEvent : event ∈ next.events := by
    rw [hd.2.2.2.2.2.2,d.emitted_event]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have early : event ∈ (MachineState.run kernel.program kernel.geometry thread kernel.profile kernel.memory
      (e.execution.oracle thread) (index+1)).events := by rw [hnext];exact newEvent
  have final :=run_event_mem_of_le kernel.program kernel.geometry thread kernel.profile kernel.memory
    (e.execution.oracle thread) admitted.instructions (index+1) (e.execution.steps thread) (by omega) event early
  have raw : event ∈ e.execution.events := (e.execution.event_mem event).mpr ⟨thread,final⟩
  have observed : event ∈ e.events := by
    simp only [ObservedExecution.events,List.mem_append]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp observed
  refine ⟨d,hd,id,?_⟩
  have he : (e.toGraph rf co sc).event? id=some event := hid
  simp [ExecutionGraph.mma16816?,he,event]

theorem consistent_completed_run_mma_result {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord kernel.geometry) (index : Nat) (s next : MachineState)
    (spec : Mma16816Instruction)
    (run : MachineState.run kernel.program kernel.geometry thread kernel.profile kernel.memory
      (e.execution.oracle thread) index=s)
    (running : s.status=.running)
    (fetch : kernel.program[s.pc]?=some ⟨none,.mma16816 spec⟩)
    (eval : s.evalMma16816 kernel.geometry thread (e.execution.oracle thread) spec=.ok next) :
    ∃ (w : ConsistencyWitness) (d : MmaData) (id : Nat) (group : Mma16816Group),
      CandidateConstraints e w ∧ d.valid s next kernel.geometry thread (e.execution.oracle thread) spec ∧
      (w.graph e).mma16816? id=some (⟨kernel.geometry.threadId thread,s.instruction,0,0⟩,d.record s spec) ∧
      (w.graph e).validMma16816Group w.mma id ⟨kernel.geometry.threadId thread,s.instruction,0,0⟩ (d.record s spec) group ∧
      (∀ lane,(group.point lane).thread ∈ kernel.geometry.threads) ∧
      ∀ i : Fin 4,next.registers (spec.destination i)=some
        (.real .f32 (mma16816Expected group.record (kernel.geometry.threadId thread).lane i)) := by
  obtain ⟨w,hw⟩:=consistent.witness
  obtain ⟨d,hd,id,he⟩:=completed_run_mma_event e consistent.1 complete thread index s next spec run running fetch eval w.rf w.co w.sc
  obtain ⟨group,hgroup,hlaunched,hresult⟩:=
    ExecutionGraph.mma16816_result_from_actual_group (w.graph e) kernel.geometry w.mma hw.mma id
      ⟨kernel.geometry.threadId thread,s.instruction,0,0⟩ (d.record s spec) he
  refine ⟨w,d,id,group,hw,hd,he,hgroup,hlaunched,?_⟩
  intro i
  rw [hd.2.2.2.2.2.2]
  have hr:=d.result_register s kernel.geometry thread spec hd.2.1 i
  have hv : d.result i=mma16816Expected group.record (kernel.geometry.threadId thread).lane i := hresult i
  exact hr.trans (congrArg (fun value=>some (Scalar.real .f32 value)) hv)

#print axioms completed_run_mma_event
#print axioms consistent_completed_run_mma_result
end PTX.Model.MachineState
