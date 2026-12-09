import Common.Proof.Relations.TensormapCauseRules
import Common.Proof.Correspondence.OrdinaryRaceCorrespondence
import Common.Proof.Relations.ProxyBasePathRules

namespace PTX.Model.ProxyFence

/-- Unranged fence domain coverage depends on actual state space,not the
chosen byte offset. No assertion about ranged directional fences. -/
theorem covers_of_same_space_no_range (fence : ProxyFence) (source destination : ByteAddress)
    (unranged : fence.range=none) (same : source.space=destination.space)
    (covered : fence.coversAddress source) : fence.coversAddress destination := by
  rcases source with ⟨sourceSpace,sourceOffset⟩
  rcases destination with ⟨destinationSpace,destinationOffset⟩
  dsimp only at same
  subst destinationSpace
  cases domain : fence.domain <;> cases sourceSpace <;>
    simpa [coversAddress,unranged,domain,ProxyFenceDomain.covers] using covered

end PTX.Model.ProxyFence

namespace PTX.Model.ExecutionGraph

/-- All facets of a well-formed operation use the same state space. The
physical bytes and virtual aliases need not be equal or injective. -/
theorem accessesAddress_same_space (graph : ExecutionGraph SymbolicByte)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (id : Nat) (first last : ByteAddress) (firstByte lastByte : PhysicalByte)
    (source : graph.accessesAddress id first firstByte)
    (destination : graph.accessesAddress id last lastByte) : first.space=last.space := by
  obtain ⟨_,left,read,leftFound,leftFacet,insideLeft⟩:=source
  obtain ⟨_,right,write,rightFound,rightFacet,insideRight⟩:=destination
  have same:=Option.some.inj (leftFound.symm.trans rightFound)
  subst right
  have interval:=MemoryOperation.wellFormed_same_interval left (wellFormed id left leftFound)
    read write leftFacet rightFacet
  exact insideLeft.1.trans (interval.1.trans insideRight.1.symm)

theorem sourceProxyBridge_transfer
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (base : Rel Nat) (oldByte byte : PhysicalByte) (x fence : Nat) (proxy : Proxy)
    (address : ByteAddress) (accessed : graph.accessesAddress x address byte)
    (bridge : graph.sourceProxyBridge base oldByte x fence proxy) :
    graph.sourceProxyBridge base byte x fence proxy := by
  obtain ⟨event,record,source,found,kind,sourceFound,mode,permits,cta,covered,ordered⟩:=bridge
  obtain ⟨point,origin,supported⟩:=valid event record (List.mem_of_getElem? found)
    (by simp [Event.rawProxyFence?,kind])
  rw [ProxyFence.supportedFor,mode] at supported
  obtain ⟨oldAddress,oldAccess,oldCover⟩:=covered
  have newCover:=record.covers_of_same_space_no_range oldAddress address supported.2.2.2.1
    (graph.accessesAddress_same_space wellFormed x oldAddress address oldByte byte oldAccess accessed) oldCover
  exact ⟨event,record,source,found,kind,sourceFound,mode,permits,cta,
    ⟨address,accessed,newCover⟩,ordered⟩

theorem destinationProxyBridge_transfer
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (base : Rel Nat) (oldByte byte : PhysicalByte) (fence y : Nat) (proxy : Proxy)
    (address : ByteAddress) (accessed : graph.accessesAddress y address byte)
    (bridge : graph.destinationProxyBridge base oldByte fence y proxy) :
    graph.destinationProxyBridge base byte fence y proxy := by
  obtain ⟨event,record,destination,found,kind,destinationFound,mode,permits,cta,covered,ordered⟩:=bridge
  obtain ⟨point,origin,supported⟩:=valid event record (List.mem_of_getElem? found)
    (by simp [Event.rawProxyFence?,kind])
  rw [ProxyFence.supportedFor,mode] at supported
  obtain ⟨oldAddress,oldAccess,oldCover⟩:=covered
  have newCover:=record.covers_of_same_space_no_range oldAddress address supported.2.2.2.1
    (graph.accessesAddress_same_space wellFormed y oldAddress address oldByte byte oldAccess accessed) oldCover
  exact ⟨event,record,destination,found,kind,destinationFound,mode,permits,cta,
    ⟨address,accessed,newCover⟩,ordered⟩

/-- Every actual bidirectional/alias route transfers to another common
virtual byte. Existing supported records supply the no-range fact; no
injective layout or global uniform-cause assumption is introduced. -/
theorem bidirectionalProxyPreservedBase_transfer
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (base : Rel Nat) (transitive : Rel.Transitive base)
    (oldByte byte : PhysicalByte) (x y : Nat) (address : ByteAddress)
    (source : graph.accessesAddress x address byte) (destination : graph.accessesAddress y address byte)
    (preserved : graph.bidirectionalProxyPreservedBase base oldByte x y) :
    graph.bidirectionalProxyPreservedBase base byte x y := by
  obtain ⟨ax,ay,px,py,_,_,proxyX,proxyY,path⟩:=preserved
  refine ⟨address,address,px,py,source,destination,proxyX,proxyY,?_⟩
  rcases path with generic | block | first | last | both
  · exact Or.inl ⟨Or.inl ⟨rfl,generic.2.2.2⟩,generic.2.1,generic.2.2.1,generic.2.2.2⟩
  · exact Or.inr (Or.inl ⟨rfl,block.2.1,block.2.2.1,block.2.2.2⟩)
  · obtain ⟨generic,fence,switch,leg⟩:=first
    exact Or.inr (Or.inr (Or.inl ⟨generic,fence,
      graph.sourceProxyBridge_transfer valid wellFormed base oldByte byte x fence px address source switch,
      Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive fence y ax ay leg⟩⟩))
  · obtain ⟨generic,fence,switch,leg⟩:=last
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨generic,fence,
      graph.destinationProxyBridge_transfer valid wellFormed base oldByte byte fence y py address destination switch,
      Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive x fence ax ay leg⟩⟩)))
  · obtain ⟨first,last,firstBridge,lastBridge,leg⟩:=both
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨first,last,
      graph.sourceProxyBridge_transfer valid wellFormed base oldByte byte x first px address source firstBridge,
      graph.destinationProxyBridge_transfer valid wellFormed base oldByte byte last y py address destination lastBridge,
      Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive first last ax ay leg⟩⟩)))

theorem proxyPreservedBaseFor_transfer_without_tensormap_destination
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (base : Rel Nat) (transitive : Rel.Transitive base)
    (oldByte byte : PhysicalByte) (x y : Nat) (address : ByteAddress)
    (source : graph.accessesAddress x address byte) (destination : graph.accessesAddress y address byte)
    (notTensorMap : ¬graph.memoryProxy y .tensormap)
    (preserved : graph.proxyPreservedBaseFor base oldByte x y) :
    graph.proxyPreservedBaseFor base byte x y := by
  rcases preserved with (bidirectional | directional) | api
  · exact Or.inl (Or.inl (graph.bidirectionalProxyPreservedBase_transfer valid wellFormed
      base transitive oldByte byte x y address source destination bidirectional))
  · obtain ⟨ax,ay,release,acquire,_,_,_,tensorMap,_⟩:=directional
    exact False.elim (notTensorMap tensorMap)
  · obtain ⟨ax,ay,px,py,first,last,_,_,proxyX,proxyY,notTensor,left,completion,right⟩:=api
    exact Or.inr ⟨address,address,px,py,first,last,source,destination,proxyX,proxyY,
      notTensor,left,completion,right⟩

#print axioms sourceProxyBridge_transfer
#print axioms bidirectionalProxyPreservedBase_transfer
#print axioms proxyPreservedBaseFor_transfer_without_tensormap_destination
end PTX.Model.ExecutionGraph
