import Common.Proof.Correspondence.AddressIndexedMemoryCorrespondence

namespace PTX.Model.ObservedExecution
variable {kernel : KernelLaunch}

theorem graph_cause_iff_address_indexed
    (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) :
    (execution.toGraph rf co sc).wgmmaAwareCause barriers matching byte x y ↔
      (execution.toGraph rf co sc).AddressIndexedCausalitySpecification barriers matching byte x y :=
  (execution.toGraph rf co sc).cause_iff_address_indexed_specification execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
    barriers matching byte x y

theorem graph_dataRace_iff_address_indexed
    (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) :
    (execution.toGraph rf co sc).toByteGraph.dataRace (execution.toGraph rf co sc).po ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching) x y ↔
      (execution.toGraph rf co sc).AddressIndexedDataRaceSpecification barriers matching x y :=
  (execution.toGraph rf co sc).dataRace_iff_address_indexed_specification execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
    barriers matching x y

theorem graph_noMixedSizeRace_iff_address_indexed
    (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (execution.toGraph rf co sc).toByteGraph.noMixedSizeRace (execution.toGraph rf co sc).po ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching) ↔
      (execution.toGraph rf co sc).AddressIndexedNoMixedSizeRaceSpecification barriers matching :=
  (execution.toGraph rf co sc).noMixedSizeRace_iff_address_indexed_specification execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
    barriers matching

theorem graph_enabled_memory_iff_address_indexed
    (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (execution.toGraph rf co sc).toByteGraph.EnabledMemoryLaws (execution.toGraph rf co sc).po ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching) ↔
      (execution.toGraph rf co sc).AddressIndexedEnabledMemorySpecification barriers matching :=
  (execution.toGraph rf co sc).enabled_memory_iff_address_indexed_specification execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
    barriers matching

theorem graph_memory_axioms_iff_address_indexed
    (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (execution.toGraph rf co sc).toByteGraph.MemoryAxioms (execution.toGraph rf co sc).po ((execution.toGraph rf co sc).wgmmaAwareCause barriers matching) ↔
      (execution.toGraph rf co sc).AddressIndexedMemoryAxiomsSpecification barriers matching :=
  (execution.toGraph rf co sc).memory_axioms_iff_address_indexed_specification execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)
    barriers matching

end PTX.Model.ObservedExecution

namespace PTX.Model

/-- All current memory fields and their ORIGINAL global guard are retained
on the SAME accepted witness. No outside noMixed or shape assumption. -/
theorem CandidateConstraints.address_indexed_memory
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness) :
    (witness.graph execution).AddressIndexedMemoryAxiomsSpecification witness.barriers witness.mbarriers :=
  (execution.graph_memory_axioms_iff_address_indexed witness.rf witness.co witness.sc
    witness.barriers witness.mbarriers).mp accepted.memory

theorem CandidateConstraints.address_indexed_enabled_memory
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness)
    (applicable : (witness.graph execution).AddressIndexedNoMixedSizeRaceSpecification
      witness.barriers witness.mbarriers) :
    (witness.graph execution).AddressIndexedEnabledMemorySpecification witness.barriers witness.mbarriers :=
  accepted.address_indexed_memory applicable

theorem Consistent.address_indexed_memory
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} (consistent : Consistent execution) :
    ∃ witness : ConsistencyWitness,CandidateConstraints execution witness ∧
      (witness.graph execution).AddressIndexedMemoryAxiomsSpecification witness.barriers witness.mbarriers := by
  obtain ⟨witness,accepted⟩:=consistent.witness
  exact ⟨witness,accepted,accepted.address_indexed_memory⟩

#print axioms ObservedExecution.graph_cause_iff_address_indexed
#print axioms ObservedExecution.graph_dataRace_iff_address_indexed
#print axioms ObservedExecution.graph_noMixedSizeRace_iff_address_indexed
#print axioms ObservedExecution.graph_enabled_memory_iff_address_indexed
#print axioms ObservedExecution.graph_memory_axioms_iff_address_indexed
#print axioms CandidateConstraints.address_indexed_memory
#print axioms Consistent.address_indexed_memory
end PTX.Model
