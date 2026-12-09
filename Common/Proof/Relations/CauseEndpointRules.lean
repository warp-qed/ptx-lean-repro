import Common.Proof.Observation.ObservationIntervalRules
import Common.PTX.MemoryModel.Consistency

namespace PTX.Model.ExecutionGraph
variable {Byte : Type}

/-- Every branch of the actual integrated proxy/completion relation retains
both real endpoint addresses at the indexed physical byte. Implicit completion
is not inserted into a transitive base closure by this proof. -/
theorem wgmmaAwareProxyPreserved_accesses
    (graph : ExecutionGraph Byte) (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (preserved : graph.wgmmaAwareProxyPreserved barriers mbarriers byte x y) :
    ∃ source destination,graph.accessesAddress x source byte ∧
      graph.accessesAddress y destination byte := by
  rcases preserved with ordinary | bulk | group | copy | bulkWgmma | copyWgmma | wgmma | descriptor
  · rcases ordinary with (bidirectional | directional) | api
    · obtain ⟨source,destination,_,_,first,last,_⟩:=bidirectional
      exact ⟨source,destination,first,last⟩
    · obtain ⟨source,destination,_,_,first,last,_⟩:=directional
      exact ⟨source,destination,first,last⟩
    · obtain ⟨source,destination,_,_,_,_,first,last,_⟩:=api
      exact ⟨source,destination,first,last⟩
  · obtain ⟨_,source,destination,_,first,last,_⟩:=bulk
    exact ⟨source,destination,first,last⟩
  · obtain ⟨_,_,_,source,destination,_,_,_,first,last,_⟩:=group
    exact ⟨source,destination,first,last⟩
  · obtain ⟨_,source,destination,_,first,last,_⟩:=copy
    exact ⟨source,destination,first,last⟩
  · obtain ⟨_,_,source,destination,_,_,first,last,_⟩:=bulkWgmma
    exact ⟨source,destination,first,last⟩
  · obtain ⟨_,_,_,source,destination,_,_,first,last,_⟩:=copyWgmma
    exact ⟨source,destination,first,last⟩
  · obtain ⟨_,_,_,_,source,destination,_,_,_,_,_,first,last,_⟩:=wgmma
    exact ⟨source,destination,first,last⟩
  · obtain ⟨_,source,destination,_,first,last,_⟩:=descriptor
    exact ⟨source,destination,first,last⟩

/-- Observation prefixes also preserve locality: full interval preservation
transfers the bridge source address back to the original observed write.
The legality premise is a derived actual-run property, not value agreement. -/
theorem wgmmaAwareCause_accesses
    (graph : ExecutionGraph Byte) (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (byte : PhysicalByte) (x y : Nat)
    (cause : graph.wgmmaAwareCause barriers mbarriers byte x y)
    (contexts : graph.ObservationAddressAgreement := by unfold ObservationAddressAgreement; intros; rfl) :
    ∃ source destination,graph.accessesAddress x source byte ∧
      graph.accessesAddress y destination byte := by
  rcases cause with preserved | ⟨middle,observation,preserved⟩
  · exact graph.wgmmaAwareProxyPreserved_accesses barriers mbarriers byte x y preserved
  · obtain ⟨source,destination,first,last⟩ :=
      graph.wgmmaAwareProxyPreserved_accesses barriers mbarriers byte middle y preserved
    refine ⟨source,destination,?_,last⟩
    exact (graph.observation_accessesAddress_iff x middle source byte observation
      (fun id operation _ found=>wellFormed id operation found)
      (sameContext:=contexts x middle source byte observation (Or.inr first))).mpr first

/-- Actual address coverage supplies a real read/write payload at that byte,
without assuming an rf source or constraining the returned value. -/
theorem accessesAddress_has_actual_payload
    (graph : ExecutionGraph Byte) (id : Nat) (address : ByteAddress) (byte : PhysicalByte)
    (accessed : graph.accessesAddress id address byte) :
    ∃ operation access value,graph.memory? id=some operation ∧
      (operation.read=some access ∨ operation.write=some access) ∧
      access.atPhysical (graph.layoutAt id) byte value := by
  obtain ⟨mapped,operation,access,found,facet,inside⟩:=accessed
  obtain ⟨value,reading⟩:=access.value_of_contains address inside
  exact ⟨operation,access,value,found,facet,address,reading,mapped⟩

#print axioms wgmmaAwareProxyPreserved_accesses
#print axioms wgmmaAwareCause_accesses
#print axioms accessesAddress_has_actual_payload
end PTX.Model.ExecutionGraph

namespace PTX.Model.ConsistencyWitness
variable {kernel : KernelLaunch}

/-- This is the same actual cause used by all22 CandidateConstraints. Every
generated common-model graph supplies endpoint legality, even before checking
Consistent/Complete. No new witness field, input condition or opcode filter. -/
theorem cause_accesses (witness : ConsistencyWitness) (execution : ObservedExecution kernel)
    (byte : PhysicalByte) (x y : Nat) (cause : witness.cause execution byte x y) :
    ∃ source destination,(witness.graph execution).accessesAddress x source byte ∧
      (witness.graph execution).accessesAddress y destination byte := by
  apply ExecutionGraph.wgmmaAwareCause_accesses (witness.graph execution) witness.barriers witness.mbarriers (contexts:=by unfold ExecutionGraph.ObservationAddressAgreement; intros; rfl)
    (fun id operation found=>(execution.graph_memory_ready witness.rf witness.co witness.sc id operation found).1)
    byte x y cause

theorem cause_has_actual_byte_endpoints
    (witness : ConsistencyWitness) (execution : ObservedExecution kernel)
    (byte : PhysicalByte) (x y : Nat) (cause : witness.cause execution byte x y) :
    (∃ operation access value,(witness.graph execution).memory? x=some operation ∧
      (operation.read=some access ∨ operation.write=some access) ∧
        access.atPhysical kernel.memory.layout byte value) ∧
    (∃ operation access value,(witness.graph execution).memory? y=some operation ∧
      (operation.read=some access ∨ operation.write=some access) ∧
        access.atPhysical kernel.memory.layout byte value) := by
  obtain ⟨source,destination,first,last⟩:=witness.cause_accesses execution byte x y cause
  exact ⟨(witness.graph execution).accessesAddress_has_actual_payload x source byte first,
    (witness.graph execution).accessesAddress_has_actual_payload y destination byte last⟩

#print axioms cause_accesses
#print axioms cause_has_actual_byte_endpoints
end PTX.Model.ConsistencyWitness
