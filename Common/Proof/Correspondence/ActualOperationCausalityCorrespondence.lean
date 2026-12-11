import Common.Proof.Correspondence.OperationAddressMemorySpecification

namespace PTX.Model.ObservedExecution
variable {kernel : KernelLaunch}

theorem graph_operation_causality_iff (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) :
    ByteGraph.ByteUnionCause ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching) x y ↔
      (execution.toGraph rf co sc).OperationCausalitySpecification barriers matching x y :=
  (execution.toGraph rf co sc).operation_causality_projection_iff execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
    barriers matching x y

theorem graph_uniform_dataRace_iff_address_operation_race (execution : ObservedExecution kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat)
    (uniform : (execution.toGraph rf co sc).toByteGraph.uniformSize x y) :
    (execution.toGraph rf co sc).toByteGraph.dataRace (execution.toGraph rf co sc).po
      ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching) x y ↔
      (execution.toGraph rf co sc).AddressOperationRaceSpecification barriers matching x y :=
  (execution.graph_uniform_dataRace_iff_operation_race readOnly rf co sc barriers matching x y uniform).trans
    ((execution.toGraph rf co sc).projected_race_iff_address_operation_race
      execution.events_proxy_fence_validity
      (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1) barriers matching x y)

theorem graph_tainted_iff_address_operation_taint (execution : ObservedExecution kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (read : Nat) (byte : PhysicalByte) :
    (execution.toGraph rf co sc).toByteGraph.tainted (execution.toGraph rf co sc).po
      ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching) read byte ↔
      (execution.toGraph rf co sc).AddressOperationTaintSpecification barriers matching read byte :=
  (execution.graph_tainted_iff_operation_taint readOnly rf co sc barriers matching read byte).trans
    ((execution.toGraph rf co sc).projected_taint_iff_address_operation_taint
      execution.events_proxy_fence_validity
      (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1) barriers matching read byte)

theorem graph_read_value_coherence_race_iff_address_specifications (execution : ObservedExecution kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (applicable : (execution.toGraph rf co sc).toByteGraph.noMixedSizeRace (execution.toGraph rf co sc).po
      ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching)) :
    ((execution.toGraph rf co sc).toByteGraph.ReadSourceLaw (execution.toGraph rf co sc).po
        ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching) ∧
      (execution.toGraph rf co sc).toByteGraph.ValueAgreement (execution.toGraph rf co sc).po
        ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching) ∧
      (execution.toGraph rf co sc).toByteGraph.CoherenceRaceFreedom (execution.toGraph rf co sc).po
        ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching)) ↔
    ((execution.toGraph rf co sc).AddressReadSourceSpecification barriers matching ∧
      (execution.toGraph rf co sc).AddressValueAgreementSpecification barriers matching ∧
      (execution.toGraph rf co sc).AddressCoherenceRaceSpecification barriers matching) :=
  (execution.graph_read_value_coherence_race_iff readOnly rf co sc barriers matching applicable).trans
    ((execution.toGraph rf co sc).projected_read_value_coherence_iff_address_specifications
      execution.events_proxy_fence_validity
      (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1) barriers matching)

theorem graph_noMixedSizeRace_implies_address_operation_guard (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (original : (execution.toGraph rf co sc).toByteGraph.noMixedSizeRace (execution.toGraph rf co sc).po
      ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching)) :
    (execution.toGraph rf co sc).AddressNoMixedSizeRaceSpecification barriers matching :=
  (execution.toGraph rf co sc).noMixedSizeRace_implies_address_operation_guard
    execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
    (fun id operation access found facet=>(execution.graph_memory_ready rf co sc id operation found).2 access facet)
    barriers matching original

end PTX.Model.ObservedExecution

namespace PTX.Model

theorem CandidateConstraints.address_operation_read_value_coherence
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (applicable : (witness.graph execution).toByteGraph.noMixedSizeRace
      (witness.graph execution).po (witness.cause execution)) :
    (witness.graph execution).AddressReadSourceSpecification witness.barriers witness.mbarriers ∧
      (witness.graph execution).AddressValueAgreementSpecification witness.barriers witness.mbarriers ∧
      (witness.graph execution).AddressCoherenceRaceSpecification witness.barriers witness.mbarriers :=
  ((witness.graph execution).projected_read_value_coherence_iff_address_specifications
    execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready witness.rf witness.co witness.sc id operation found).1)
    witness.barriers witness.mbarriers).mp (accepted.operation_read_value_coherence_actual readOnly applicable)

theorem Consistent.address_operation_read_value_coherence
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} (consistent : Consistent execution)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program) :
    ∃ witness : ConsistencyWitness,CandidateConstraints execution witness ∧
      ((witness.graph execution).toByteGraph.noMixedSizeRace (witness.graph execution).po (witness.cause execution) →
        (witness.graph execution).AddressReadSourceSpecification witness.barriers witness.mbarriers ∧
        (witness.graph execution).AddressValueAgreementSpecification witness.barriers witness.mbarriers ∧
        (witness.graph execution).AddressCoherenceRaceSpecification witness.barriers witness.mbarriers) := by
  obtain ⟨witness,accepted⟩:=consistent.witness
  exact ⟨witness,accepted,accepted.address_operation_read_value_coherence readOnly⟩

#print axioms ObservedExecution.graph_operation_causality_iff
#print axioms ObservedExecution.graph_uniform_dataRace_iff_address_operation_race
#print axioms ObservedExecution.graph_tainted_iff_address_operation_taint
#print axioms ObservedExecution.graph_read_value_coherence_race_iff_address_specifications
#print axioms ObservedExecution.graph_noMixedSizeRace_implies_address_operation_guard
#print axioms CandidateConstraints.address_operation_read_value_coherence
#print axioms Consistent.address_operation_read_value_coherence
end PTX.Model
