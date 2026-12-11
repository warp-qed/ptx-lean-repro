import Common.PTX.MemoryModel.Relations.Communication
import Common.Proof.Execution.Memory.GraphMemoryEventInvariantRules

namespace PTX.Model.ByteGraph
variable {Byte : Type}

/-- Direct observation uses moral strength; its only intermediate nodes are
RMWs with actual read/write facets. Therefore the full virtual footprint is
preserved along a whole observation chain, not merely one shared byte.
No transitivity of scope inclusion, causality or moral strength is assumed. -/
theorem Observation.same_interval {g : ByteGraph Byte} {po : Rel Nat} {x y : Nat}
    (observation : g.Observation po x y)
    (first last : MemoryOperation Byte) (source destination : MemoryAccess Byte)
    (firstFound : g.operation x=some first) (lastFound : g.operation y=some last)
    (sourceFacet : first.read=some source ∨ first.write=some source)
    (destinationFacet : last.read=some destination ∨ last.write=some destination) :
    source.footprint.completelyOverlap destination.footprint := by
  induction observation generalizing first last source destination with
  | direct strong reading=>
    obtain ⟨left,right,leftFound,rightFound,related⟩:=strong
    have sameLeft:=Option.some.inj (leftFound.symm.trans firstFound)
    have sameRight:=Option.some.inj (rightFound.symm.trans lastFound)
    subst first
    subst last
    exact related.2.2 source destination sourceFacet destinationFacet
  | throughRMW before atomic after firstIH lastIH=>
    obtain ⟨middle,middleFound,_,read,write,readFacet,writeFacet,_⟩:=atomic
    have left:=firstIH first middle source read firstFound middleFound sourceFacet (Or.inl readFacet)
    have right:=lastIH middle last read destination middleFound lastFound (Or.inl readFacet) destinationFacet
    exact ⟨left.1.trans right.1,left.2.1.trans right.2.1,left.2.2.trans right.2.2⟩

theorem Observation.same_proxy {g : ByteGraph Byte} {po : Rel Nat} {x y : Nat}
    (observation : g.Observation po x y)
    (first last : MemoryOperation Byte)
    (firstFound : g.operation x=some first) (lastFound : g.operation y=some last) :
    first.attributes.proxy=last.attributes.proxy := by
  induction observation generalizing first last with
  | direct strong reading=>
    obtain ⟨left,right,leftFound,rightFound,related⟩:=strong
    have sameLeft:=Option.some.inj (leftFound.symm.trans firstFound)
    have sameRight:=Option.some.inj (rightFound.symm.trans lastFound)
    subst first
    subst last
    exact related.2.1
  | throughRMW before atomic after firstIH lastIH=>
    obtain ⟨middle,middleFound,_⟩:=atomic
    exact (firstIH first middle firstFound middleFound).trans
      (lastIH middle last middleFound lastFound)

/-- Endpoint operations exist even before requiring value agreement:
observation is built from actual strong operation pairs. -/
theorem Observation.endpoints {g : ByteGraph Byte} {po : Rel Nat} {x y : Nat}
    (observation : g.Observation po x y) :
    (∃ first,g.operation x=some first) ∧ (∃ last,g.operation y=some last) := by
  induction observation with
  | direct strong reading=>
    obtain ⟨first,last,firstFound,lastFound,_⟩:=strong
    exact ⟨⟨first,firstFound⟩,⟨last,lastFound⟩⟩
  | throughRMW before atomic after firstIH lastIH=>
    exact ⟨firstIH.1,lastIH.2⟩

#print axioms Observation.same_interval
#print axioms Observation.same_proxy
end PTX.Model.ByteGraph


namespace PTX.Model.MemoryOperation

theorem wellFormed_has_facet {Byte : Type} (operation : MemoryOperation Byte)
    (well : operation.wellFormed) :
    ∃ access,operation.read=some access ∨ operation.write=some access := by
  cases kind : operation.kind with
  | load=>
    have checked:=well
    rw [wellFormed,kind] at checked
    obtain ⟨_,⟨access,reading⟩,_⟩:=checked
    exact ⟨access,Or.inl reading⟩
  | store=>
    have checked:=well
    rw [wellFormed,kind] at checked
    obtain ⟨_,_,⟨access,writing⟩,_⟩:=checked
    exact ⟨access,Or.inr writing⟩
  | atomic | reduction=>
    have checked:=well
    rw [wellFormed,kind] at checked
    obtain ⟨_,⟨_,read,write,reading,writing,_⟩,_⟩:=checked
    exact ⟨read,Or.inl reading⟩
  | tensorMapReplace=>
    have checked:=well
    rw [wellFormed,kind] at checked
    obtain ⟨_,_,_,read,write,reading,_⟩:=checked
    exact ⟨read,Or.inl reading⟩


end PTX.Model.MemoryOperation

namespace PTX.Model.ExecutionGraph
variable {Byte : Type}

/-- A locality premise for a derived endpoint-transfer theorem,not a new
runtime memory axiom. It must be derived from actual allocation contexts;
it is definitionally true on every fixed single-launch graph. -/
def ObservationAddressAgreement (graph : ExecutionGraph Byte) : Prop :=
  ∀ x y address byte,graph.toByteGraph.Observation graph.po x y →
    (graph.accessesAddress x address byte ∨ graph.accessesAddress y address byte) →
      graph.layoutAt x address=graph.layoutAt y address

/-- Every actual virtual address and its physical mapping can be transferred
between observation endpoints. This retains addresses, aliases and proxies;
it does not infer transitivity of the full cause relation. -/
theorem observation_accessesAddress_iff
    (graph : ExecutionGraph Byte) (x y : Nat) (address : ByteAddress) (byte : PhysicalByte)
    (observation : graph.toByteGraph.Observation graph.po x y)
    (wellFormed : ∀ id operation,(id=x ∨ id=y) →
      graph.memory? id=some operation → operation.wellFormed)
    (sameContext : graph.layoutAt x address=graph.layoutAt y address := by first | assumption | rfl) :
    graph.accessesAddress x address byte ↔ graph.accessesAddress y address byte := by
  obtain ⟨⟨first,firstFound⟩,⟨last,lastFound⟩⟩:=observation.endpoints
  obtain ⟨source,sourceFacet⟩:=MemoryOperation.wellFormed_has_facet first
    (wellFormed x first (Or.inl rfl) firstFound)
  obtain ⟨destination,destinationFacet⟩:=MemoryOperation.wellFormed_has_facet last
    (wellFormed y last (Or.inr rfl) lastFound)
  constructor
  · rintro ⟨mapped,actual,access,found,facet,inside⟩
    have same:=Option.some.inj (firstFound.symm.trans found)
    subst actual
    have interval:=observation.same_interval first last access destination
      firstFound lastFound facet destinationFacet
    refine ⟨sameContext.symm.trans mapped,last,destination,lastFound,destinationFacet,?_⟩
    simpa only [Footprint.contains,←interval.1,←interval.2.1,←interval.2.2] using inside
  · rintro ⟨mapped,actual,access,found,facet,inside⟩
    have same:=Option.some.inj (lastFound.symm.trans found)
    subst actual
    have interval:=observation.same_interval first last source access
      firstFound lastFound sourceFacet facet
    refine ⟨sameContext.trans mapped,first,source,firstFound,sourceFacet,?_⟩
    simpa only [Footprint.contains,interval.1,interval.2.1,interval.2.2] using inside

#print axioms observation_accessesAddress_iff
end PTX.Model.ExecutionGraph

namespace PTX.Model.ObservedExecution
variable {kernel : KernelLaunch}

/-- The endpoint legality premise is derived from the common actual graph:
no Kernel Pre, Consistent, Complete or opcode subset is introduced. -/
theorem graph_observation_accessesAddress_iff (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (address : ByteAddress) (byte : PhysicalByte)
    (observation : (execution.toGraph rf co sc).toByteGraph.Observation
      (execution.toGraph rf co sc).po x y) :
    (execution.toGraph rf co sc).accessesAddress x address byte ↔
      (execution.toGraph rf co sc).accessesAddress y address byte := by
  apply ExecutionGraph.observation_accessesAddress_iff (execution.toGraph rf co sc) x y address byte observation (sameContext:=rfl)
  intro id operation endpoint found
  exact (execution.graph_memory_ready rf co sc id operation found).1

#print axioms graph_observation_accessesAddress_iff
end PTX.Model.ObservedExecution
