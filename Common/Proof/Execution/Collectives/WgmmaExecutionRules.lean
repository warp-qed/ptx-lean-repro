import Common.PTX.MemoryModel.Consistency
import Common.Proof.Execution.Trace.RunRules
import Common.Proof.Execution.Trace.RunEventRules
import Common.Proof.Execution.Collectives.WgmmaDataRules

namespace PTX.Model.MachineState

theorem completed_run_wgmma_event {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (admitted : KernelAdmitted kernel) (complete : e.execution.Complete)
    (thread : ThreadCoord kernel.geometry) (index : Nat) (s next : MachineState)
    (spec : WgmmaInstruction)
    (run : MachineState.run kernel.program kernel.geometry thread kernel.profile kernel.memory
      (e.execution.oracle thread) index=s)
    (running : s.status=.running)
    (fetch : kernel.program[s.pc]?=some ⟨none,.wgmma spec⟩)
    (eval : s.evalWgmma kernel.geometry thread kernel.memory (e.execution.oracle thread) spec=.ok next)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ d : WgmmaData spec,d.Valid s next kernel.geometry thread kernel.memory (e.execution.oracle thread) ∧
      ∃ id,(e.toGraph rf co sc).wgmmaIssue? id=some
        (⟨kernel.geometry.threadId thread,s.instruction,0,0⟩,⟨spec.n,d.record s⟩) := by
  obtain ⟨d,hd⟩:=evalWgmma_data_provenance s next kernel.geometry thread kernel.memory (e.execution.oracle thread) spec eval
  let event:=d.operation s kernel.geometry thread
  have hnext:=run_step_of_eval kernel.program kernel.geometry thread kernel.profile kernel.memory
    (e.execution.oracle thread) index s next (.wgmma spec) run running fetch eval
  have bound:=running_index_before_exit kernel.program kernel.geometry thread kernel.profile kernel.memory
    (e.execution.oracle thread) (e.execution.steps thread) index (complete thread) (by rw [run];exact running)
  have newEvent : event ∈ next.events := by
    rw [hd.nextState,d.emitted_events]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    simp [event]
  have early : event ∈ (MachineState.run kernel.program kernel.geometry thread kernel.profile kernel.memory
      (e.execution.oracle thread) (index+1)).events := by rw [hnext];exact newEvent
  have final:=run_event_mem_of_le kernel.program kernel.geometry thread kernel.profile kernel.memory
    (e.execution.oracle thread) admitted.instructions (index+1) (e.execution.steps thread) (by omega) event early
  have raw : event ∈ e.execution.events := (e.execution.event_mem event).mpr ⟨thread,final⟩
  have observed : event ∈ e.events := by
    simp only [ObservedExecution.events,List.mem_append]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp observed
  refine ⟨d,hd,id,?_⟩
  have he : (e.toGraph rf co sc).event? id=some event := hid
  simp [ExecutionGraph.wgmmaIssue?,he,event,WgmmaData.operation]

theorem consistent_completed_run_wgmma_group {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord kernel.geometry) (index : Nat) (s next : MachineState)
    (spec : WgmmaInstruction)
    (run : MachineState.run kernel.program kernel.geometry thread kernel.profile kernel.memory
      (e.execution.oracle thread) index=s)
    (running : s.status=.running)
    (fetch : kernel.program[s.pc]?=some ⟨none,.wgmma spec⟩)
    (eval : s.evalWgmma kernel.geometry thread kernel.memory (e.execution.oracle thread) spec=.ok next) :
    ∃ (w : ConsistencyWitness) (d : WgmmaData spec) (id : Nat) (group : WgmmaGroup spec.n),
      CandidateConstraints e w ∧ d.Valid s next kernel.geometry thread kernel.memory (e.execution.oracle thread) ∧
      (w.graph e).wgmmaIssue? id=some (⟨kernel.geometry.threadId thread,s.instruction,0,0⟩,⟨spec.n,d.record s⟩) ∧
      (w.graph e).validWgmmaGroup w.wgmma id
        ⟨kernel.geometry.threadId thread,s.instruction,0,0⟩ (d.record s) group ∧
      (∀ lane,(group.point lane).thread ∈ kernel.geometry.threads) ∧
      ((w.graph e).wgmmaGroupSynchronized e.execution (w.cause e) group →
        ∀ i,next.registers (spec.destination i)=some
          (.real .f32 (wgmma64Expected group.record (wgmmaThreadLane (kernel.geometry.threadId thread)) i))) := by
  obtain ⟨w,hw⟩:=consistent.witness
  obtain ⟨d,hd,id,he⟩:=completed_run_wgmma_event e consistent.1 complete thread index s next spec
    run running fetch eval w.rf w.co w.sc
  obtain ⟨group,hgroup,hlaunched⟩:=hw.wgmma.groups.complete id
    ⟨kernel.geometry.threadId thread,s.instruction,0,0⟩ spec.n (d.record s) he
  refine ⟨w,d,id,group,hw,hd,he,hgroup,hlaunched,?_⟩
  intro safe i
  have result:=hw.wgmma.result id ⟨kernel.geometry.threadId thread,s.instruction,0,0⟩
    spec.n (d.record s) group he hgroup safe i
  rw [hd.nextState]
  exact (d.result_register s kernel.geometry thread hd.distinct i).trans
    (congrArg (fun value=>some (Scalar.real .f32 value)) result)

#print axioms completed_run_wgmma_event
#print axioms consistent_completed_run_wgmma_group
end PTX.Model.MachineState
