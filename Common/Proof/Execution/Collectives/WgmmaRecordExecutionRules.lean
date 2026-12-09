import Common.Proof.Execution.Collectives.WgmmaExecutionRules
import Common.Proof.Execution.Collectives.WgmmaRecordRules
namespace PTX.Model.MachineState

theorem completed_run_wgmma_record_event {launch : KernelLaunch} (e : ObservedExecution launch)
    (admitted : KernelAdmitted launch) (complete : e.execution.Complete)
    (thread : ThreadCoord launch.geometry) (index : Nat) (s next : MachineState)
    (spec : WgmmaInstruction) (data : WgmmaData spec)
    (run : MachineState.run launch.program launch.geometry thread launch.profile launch.memory
      (e.execution.oracle thread) index=s)
    (running : s.status=.running)
    (fetch : launch.program[s.pc]?=some ⟨none,.wgmma spec⟩)
    (valid : data.Valid s next launch.geometry thread launch.memory (e.execution.oracle thread))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ operation,(e.toGraph rf co sc).wgmmaIssue? operation=some
      (⟨launch.geometry.threadId thread,s.instruction,0,0⟩,⟨spec.n,data.record s⟩) := by
  have evaluation:=evalWgmma_of_data s next launch.geometry thread launch.memory
    (e.execution.oracle thread) spec data valid
  obtain ⟨actual,actualValid,operation,event⟩:=completed_run_wgmma_event e admitted complete thread index
    s next spec run running fetch evaluation rf co sc
  have records:=data.record_unique actual s next launch.geometry thread launch.memory
    (e.execution.oracle thread) valid actualValid
  rw [←records] at event
  exact ⟨operation,event⟩

/-- A fixed common witness supplies matching and the guarded value rule for
every actual issue. It never chooses a different graph per operation. -/
theorem constraints_completed_run_wgmma_group {launch : KernelLaunch} (e : ObservedExecution launch)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted launch) (complete : e.execution.Complete)
    (thread : ThreadCoord launch.geometry) (index : Nat) (s next : MachineState)
    (spec : WgmmaInstruction) (data : WgmmaData spec)
    (run : MachineState.run launch.program launch.geometry thread launch.profile launch.memory
      (e.execution.oracle thread) index=s)
    (running : s.status=.running)
    (fetch : launch.program[s.pc]?=some ⟨none,.wgmma spec⟩)
    (valid : data.Valid s next launch.geometry thread launch.memory (e.execution.oracle thread)) :
    ∃ (operation : Nat) (group : WgmmaGroup spec.n),
      (w.graph e).wgmmaIssue? operation=some
        (⟨launch.geometry.threadId thread,s.instruction,0,0⟩,⟨spec.n,data.record s⟩) ∧
      (w.graph e).validWgmmaGroup w.wgmma operation
        ⟨launch.geometry.threadId thread,s.instruction,0,0⟩ (data.record s) group ∧
      (∀ lane,(group.point lane).thread∈launch.geometry.threads) ∧
      ((w.graph e).wgmmaGroupSynchronized e.execution (w.cause e) group →
        ∀ element,next.registers (spec.destination element)=some
          (.real .f32 (wgmma64Expected group.record (wgmmaThreadLane (launch.geometry.threadId thread)) element))) := by
  obtain ⟨operation,event⟩:=completed_run_wgmma_record_event e admitted complete thread index s next spec data
    run running fetch valid w.rf w.co w.sc
  obtain ⟨group,matched,launched⟩:=constraints.wgmma.groups.complete operation
    ⟨launch.geometry.threadId thread,s.instruction,0,0⟩ spec.n (data.record s) event
  refine ⟨operation,group,event,matched,launched,?_⟩
  intro safe element
  have productRule:=constraints.wgmma.result operation ⟨launch.geometry.threadId thread,s.instruction,0,0⟩
    spec.n (data.record s) group event matched safe element
  rw [valid.nextState]
  exact (data.result_register s launch.geometry thread valid.distinct element).trans
    (congrArg (fun value=>some (Scalar.real .f32 value)) productRule)

#print axioms completed_run_wgmma_record_event
#print axioms constraints_completed_run_wgmma_group
end PTX.Model.MachineState
