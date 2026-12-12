import Common.Proof.Correspondence.WgmmaProtocolContextRules
import Common.Proof.Execution.Collectives.WgmmaRecordExecutionRules

namespace PTX.Model.MachineState

/-- Actual complete unified execution,not a hand-built protocol graph.
Input/Oracle values come from the successful original evaluator. A single
original22 witness supplies matching and the conditional matrix result. -/
theorem constraints_completed_run_paper_wgmma {launch : KernelLaunch} (e : ObservedExecution launch)
    (witness : ConsistencyWitness) (checks : CandidateConstraints e witness)
    (admitted : KernelAdmitted launch) (complete : e.execution.Complete)
    (thread : ThreadCoord launch.geometry) (index : Nat) (state next : MachineState)
    (spec : WgmmaInstruction) (data : WgmmaData spec)
    (run : MachineState.run launch.program launch.geometry thread launch.profile launch.memory
      (e.execution.oracle thread) index=state)
    (running : state.status=.running)
    (fetch : launch.program[state.pc]?=some ⟨none,.wgmma spec⟩)
    (valid : data.Valid state next launch.geometry thread launch.memory (e.execution.oracle thread)) :
    ∃ (operation : Nat) (group : WgmmaGroup spec.n),
      PaperWgmma.IssueAt (witness.graph e) operation
        ⟨launch.geometry.threadId thread,state.instruction,0,0⟩ (data.record state) ∧
      PaperWgmma.Group (witness.graph e) witness.wgmma operation
        ⟨launch.geometry.threadId thread,state.instruction,0,0⟩ (data.record state) group ∧
      (∀ lane,(group.point lane).thread∈launch.geometry.threads) ∧
      (∀ element,next.registers (spec.destination element)=some (.real .f32 (data.result element))) ∧
      ((witness.graph e).toByteGraph.noMixedSizeRace (witness.graph e).po (witness.cause e) →
        (∀ lane,WgmmaRegisterSpecification.RegisterSafe (witness.graph e) e.execution
          (group.id lane) (group.point lane) (group.record lane)) →
        (witness.graph e).wgmmaGroupInputsUntainted (witness.cause e) group →
        WgmmaFragmentSpecification.Result group.record
          (wgmmaThreadLane (launch.geometry.threadId thread)) data.result) := by
  obtain ⟨operation,found⟩ := completed_run_wgmma_record_event e admitted complete thread index
    state next spec data run running fetch valid witness.rf witness.co witness.sc
  have actual := (PaperWgmma.issue_view (witness.graph e) operation _ (data.record state)).mp found
  have protocol := (PaperWgmma.full_rules_iff _ _ _ _ _).mp checks.wgmma
  obtain ⟨group,matched,launched⟩ := protocol.groups.complete operation
    ⟨launch.geometry.threadId thread,state.instruction,0,0⟩ spec.n (data.record state) actual
  refine ⟨operation,group,actual,matched,launched,?_,?_⟩
  · intro element
    rw [valid.nextState]
    exact data.result_register state launch.geometry thread valid.distinct element
  · intro noMixed registers untainted
    exact protocol.result operation ⟨launch.geometry.threadId thread,state.instruction,0,0⟩
      spec.n (data.record state) group actual matched noMixed registers untainted

#print axioms constraints_completed_run_paper_wgmma
end PTX.Model.MachineState
