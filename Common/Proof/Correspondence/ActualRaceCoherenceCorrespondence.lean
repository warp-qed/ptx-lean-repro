import Common.Proof.Execution.Memory.GraphMemoryWidthRules

namespace PTX.Model.ObservedExecution
variable {kernel : KernelLaunch}

theorem graph_uniform_dataRace_iff_operation_race (execution : ObservedExecution kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (uniform : (execution.toGraph rf co sc).toByteGraph.uniformSize x y) :
    (execution.toGraph rf co sc).toByteGraph.dataRace (execution.toGraph rf co sc).po
      ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers) x y ↔
    (execution.toGraph rf co sc).toByteGraph.OperationRaceSpecification (execution.toGraph rf co sc).po
      ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers) x y := by
  by_cases conflict : (execution.toGraph rf co sc).toByteGraph.conflict x y
  · have proxies:=(execution.graph_uniform_conflicts_avoid_tensormap readOnly rf co sc) x y uniform conflict
    exact (execution.toGraph rf co sc).uniform_dataRace_iff_operation_race_with_completions
      execution.events_proxy_fence_validity
      (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
      (fun id operation access found facet=>(execution.graph_memory_ready rf co sc id operation found).2 access facet)
      barriers mbarriers x y uniform proxies.1 proxies.2
  · constructor
    · rintro ⟨byte,racing⟩
      exact False.elim (conflict ⟨byte,racing.1⟩)
    · intro racing
      exact False.elim (conflict ((execution.graph_conflict_iff_virtual rf co sc x y).mpr racing.1))

theorem graph_tainted_iff_operation_taint (execution : ObservedExecution kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (read : Nat) (byte : PhysicalByte) :
    (execution.toGraph rf co sc).toByteGraph.tainted (execution.toGraph rf co sc).po
      ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers) read byte ↔
    (execution.toGraph rf co sc).toByteGraph.OperationTaintSpecification (execution.toGraph rf co sc).po
      ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers) read byte :=
  (execution.toGraph rf co sc).tainted_iff_operation_taint_with_completions
    execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
    (fun id operation access found facet=>(execution.graph_memory_ready rf co sc id operation found).2 access facet)
    barriers mbarriers (execution.graph_uniform_conflicts_avoid_tensormap readOnly rf co sc) read byte

/-- Joint same-rf/co/cause comparison retains the ORIGINAL noMixedSizeRace
applicability guard. Actual-event shape is derived for programs without descriptor updates.
ByteUnionCause is still a comparison projection,not yet an independently
certified complete ISA operation-cause relation. -/
theorem graph_read_value_coherence_race_iff (execution : ObservedExecution kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (applicable : (execution.toGraph rf co sc).toByteGraph.noMixedSizeRace
      (execution.toGraph rf co sc).po
      ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers)) :
    ((execution.toGraph rf co sc).toByteGraph.ReadSourceLaw (execution.toGraph rf co sc).po
        ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers) ∧
      (execution.toGraph rf co sc).toByteGraph.ValueAgreement (execution.toGraph rf co sc).po
        ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers) ∧
      (execution.toGraph rf co sc).toByteGraph.CoherenceRaceFreedom (execution.toGraph rf co sc).po
        ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers)) ↔
    ((execution.toGraph rf co sc).toByteGraph.OperationReadSourceSpecification (execution.toGraph rf co sc).po
        ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers) ∧
      (execution.toGraph rf co sc).toByteGraph.OperationValueAgreementSpecification (execution.toGraph rf co sc).po
        ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers) ∧
      (execution.toGraph rf co sc).toByteGraph.OperationCoherenceRaceSpecification (execution.toGraph rf co sc).po
        ((execution.toGraph rf co sc).wgmmaAwareCause barriers mbarriers)) :=
  (execution.toGraph rf co sc).read_value_coherence_race_iff_with_completions
    execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
    (fun id operation access found facet=>(execution.graph_memory_ready rf co sc id operation found).2 access facet)
    barriers mbarriers (execution.graph_uniform_conflicts_avoid_tensormap readOnly rf co sc) applicable

end PTX.Model.ObservedExecution

namespace PTX.Model

/-- Same accepted candidate,original applicability guard,no external shape
obligation inside the displayed syntactic program scope; no strengthened Kernel Pre. -/
theorem CandidateConstraints.operation_read_value_coherence_actual
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (applicable : (witness.graph execution).toByteGraph.noMixedSizeRace
      (witness.graph execution).po (witness.cause execution)) :
    (witness.graph execution).toByteGraph.OperationReadSourceSpecification
      (witness.graph execution).po (witness.cause execution) ∧
    (witness.graph execution).toByteGraph.OperationValueAgreementSpecification
      (witness.graph execution).po (witness.cause execution) ∧
    (witness.graph execution).toByteGraph.OperationCoherenceRaceSpecification
      (witness.graph execution).po (witness.cause execution) :=
  accepted.operation_read_value_coherence
    (execution.graph_uniform_conflicts_avoid_tensormap readOnly witness.rf witness.co witness.sc) applicable

/-- Unified Consistent retains its actual accepted witness. The original
mixed-size applicability remains an implication,never a new Pre assumption. -/
theorem Consistent.operation_read_value_coherence_actual
    {kernel : KernelLaunch} {execution : ObservedExecution kernel}
    (consistent : Consistent execution)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program) :
    ∃ witness : ConsistencyWitness,CandidateConstraints execution witness ∧
      ((witness.graph execution).toByteGraph.noMixedSizeRace
        (witness.graph execution).po (witness.cause execution) →
        (witness.graph execution).toByteGraph.OperationReadSourceSpecification
          (witness.graph execution).po (witness.cause execution) ∧
        (witness.graph execution).toByteGraph.OperationValueAgreementSpecification
          (witness.graph execution).po (witness.cause execution) ∧
        (witness.graph execution).toByteGraph.OperationCoherenceRaceSpecification
          (witness.graph execution).po (witness.cause execution)) := by
  obtain ⟨witness,accepted⟩:=consistent.witness
  exact ⟨witness,accepted,accepted.operation_read_value_coherence_actual readOnly⟩

#print axioms ObservedExecution.graph_uniform_dataRace_iff_operation_race
#print axioms Consistent.operation_read_value_coherence_actual
#print axioms ObservedExecution.graph_tainted_iff_operation_taint
#print axioms ObservedExecution.graph_read_value_coherence_race_iff
#print axioms CandidateConstraints.operation_read_value_coherence_actual
end PTX.Model
