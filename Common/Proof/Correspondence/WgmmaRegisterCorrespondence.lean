import Common.Proof.Correspondence.WgmmaRegisterSpecification
import Common.Proof.Execution.State.RegisterUseProvenance

namespace PTX.Model.WgmmaRegisterSpecification

theorem untouched_iff {kernel : KernelLaunch} (execution : ExecutionCandidate kernel)
    (thread : ThreadId) (first last : Nat) (register : Register) :
    execution.noOrdinaryRegisterTouch thread first last register ↔
      Untouched execution thread first last register := by
  constructor
  · intro safe coord index use owner actual afterFirst beforeLast
    constructor
    · intro read
      exact safe use.dynamicInstruction afterFirst beforeLast
        ⟨coord,owner,Or.inl ⟨index,use,actual,rfl,read⟩⟩
    · intro write
      exact safe use.dynamicInstruction afterFirst beforeLast
        ⟨coord,owner,Or.inr ⟨index,use,actual,rfl,write⟩⟩
  · intro safe instruction afterFirst beforeLast touch
    obtain ⟨coord,owner,read|write⟩ := touch
    · obtain ⟨index,use,actual,same,member⟩ := read
      exact (safe coord index use owner actual (same ▸ afterFirst) (same ▸ beforeLast)).1 member
    · obtain ⟨index,use,actual,same,member⟩ := write
      exact (safe coord index use owner actual (same ▸ afterFirst) (same ▸ beforeLast)).2 member

theorem protected_iff {n : WgmmaN} (record : WgmmaIssueRecord n) (register : Register) :
    register∈record.protectedRegisters ↔ Protected record register := by
  cases storage : record.aStorage <;>
    simp [WgmmaIssueRecord.protectedRegisters,WgmmaIssueRecord.accumulatorRegisters,
      WgmmaIssueRecord.fragmentRegisters,Protected,storage]

theorem accumulator_chain_iff {n m : WgmmaN} (first : WgmmaIssueRecord n)
    (last : WgmmaIssueRecord m) (register : Register) :
    ExecutionGraph.defaultWgmmaAccumulatorOrder first last register ↔
      AccumulatorChain first last register := by
  cases left : first.aStorage <;> cases right : last.aStorage <;>
    simp [ExecutionGraph.defaultWgmmaAccumulatorOrder,WgmmaIssueRecord.accumulatorRegisters,
      WgmmaIssueRecord.fragmentRegisters,AccumulatorChain,left,right]

theorem group_completed_iff (graph : ExecutionGraph SymbolicByte) (issue waitId : Nat) :
    graph.requiredGroup issue waitId ↔ GroupCompleted graph issue waitId := by
  simp only [ExecutionGraph.requiredGroup,GroupCompleted,graph.async_issue_iff_raw,
    graph.async_wait_iff_raw,graph.first_commit_iff_specification,graph.commits_before_eq_specification]

theorem control_view (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : WgmmaControlRecord) :
    graph.wgmmaControl? id=some (point,record) ↔
      graph.event? id=some ⟨.program point,.wgmmaControl record⟩ := by
  constructor
  · intro found
    unfold ExecutionGraph.wgmmaControl? at found
    cases actual : graph.event? id with
    | none => simp [actual] at found
    | some event =>
      rcases event with ⟨origin,kind⟩
      cases origin <;> cases kind <;> simp_all
  · intro found
    simp [ExecutionGraph.wgmmaControl?,found]

theorem fenced_iff {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) {n : WgmmaN} (point : ProgramPoint)
    (record : WgmmaIssueRecord n) (register : Register) :
    graph.registerFencedForWgmma execution point record register ↔
      Fenced graph execution point record register := by
  simp only [ExecutionGraph.registerFencedForWgmma,Fenced,control_view,untouched_iff,
    protected_iff,accumulator_chain_iff]

theorem wait_protected_iff {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) {n : WgmmaN} (operation : Nat)
    (point : ProgramPoint) (record : WgmmaIssueRecord n) (register : Register) :
    graph.wgmmaWaitBeforeRegisterUse execution operation point record register ↔
      WaitProtected graph execution operation point record register := by
  simp only [ExecutionGraph.wgmmaWaitBeforeRegisterUse,WaitProtected,group_completed_iff,
    graph.async_wait_iff_raw,untouched_iff,protected_iff,accumulator_chain_iff]

theorem register_safe_iff {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) {n : WgmmaN} (operation : Nat)
    (point : ProgramPoint) (record : WgmmaIssueRecord n) :
    graph.wgmmaRegisterSafe execution operation point record ↔
      RegisterSafe graph execution operation point record := by
  simp only [ExecutionGraph.wgmmaRegisterSafe,RegisterSafe,protected_iff,fenced_iff,wait_protected_iff]

/-- Under the original foundation admission the interval uses real dynamic
instruction numbers, not event-list indices or an external register trace. -/
theorem untouched_prefix_source {kernel : KernelLaunch} (execution : ExecutionCandidate kernel)
    (admission : checkFoundationProgram kernel.program=.ok ())
    (thread : ThreadId) (first last : Nat) (register : Register)
    (safe : Untouched execution thread first last register)
    (coord : ThreadCoord kernel.geometry) (index : Nat) (use : InstructionRegisterUse)
    (owner : kernel.geometry.threadId coord=thread)
    (actual : execution.registerUseAt coord index=some use)
    (afterFirst : first < index+1) (beforeLast : index+1 < last) :
    use.dynamicInstruction=index+1 ∧
      register∉use.ordinaryFootprint.reads ∧ register∉use.ordinaryFootprint.writes ∧
      ∃ instruction,
        kernel.program[(MachineState.run kernel.program kernel.geometry coord kernel.profile kernel.memory
          (execution.oracle coord) index).pc]?=some instruction ∧
        use.ordinaryFootprint=instruction.ordinaryRegisterFootprint
          (MachineState.run kernel.program kernel.geometry coord kernel.profile kernel.memory
            (execution.oracle coord) index) := by
  have clock := execution.registerUseAt_instruction admission coord index use actual
  obtain ⟨before,running,instruction,fetched,pc,footprint⟩ :=
    execution.registerUseAt_source coord index use actual
  have untouched := safe coord index use owner actual (by omega) (by omega)
  exact ⟨clock,untouched.1,untouched.2,instruction,fetched,footprint⟩

#print axioms untouched_iff
#print axioms protected_iff
#print axioms accumulator_chain_iff
#print axioms group_completed_iff
#print axioms fenced_iff
#print axioms wait_protected_iff
#print axioms register_safe_iff
#print axioms untouched_prefix_source
end PTX.Model.WgmmaRegisterSpecification
