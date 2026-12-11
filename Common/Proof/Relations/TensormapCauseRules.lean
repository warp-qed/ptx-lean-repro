import Common.Proof.Relations.GraphProxyEventRules
import Common.Proof.Relations.CauseEndpointRules

namespace PTX.Model.ExecutionGraph
variable {Byte : Type}

theorem wgmmaReadOf_memoryProxy (graph : ExecutionGraph Byte) (operation read : Nat)
    (source : graph.wgmmaReadOf operation read) : graph.memoryProxy read .async := by
  obtain ⟨issue,memory,_,_,found,_,attributes⟩:=source
  exact ⟨memory,found,congrArg MemoryAttributes.proxy attributes⟩

end PTX.Model.ExecutionGraph

namespace PTX.Model.ProxyFence

theorem supported_bidirectional_not_tensormap
    (fence : ProxyFence) (thread : ThreadId) (supported : fence.supportedFor thread)
    (mode : fence.mode=.bidirectional) : ¬fence.permits .generic .tensormap := by
  rw [supportedFor,mode] at supported
  simp only [permits,supported.1,supported.2.1,mode]
  decide

end PTX.Model.ProxyFence

namespace PTX.Model.ExecutionGraph

/-- Actual run provenance excludes fictitious bidirectional tensormap fences.
This is a derived event invariant,not a new candidate condition. -/
theorem no_bidirectional_tensormap_destination
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (base : Rel Nat) (byte : PhysicalByte) (fence destination : Nat) :
    ¬graph.destinationProxyBridge base byte fence destination .tensormap := by
  rintro ⟨event,record,target,found,kind,_,mode,permits,_⟩
  obtain ⟨point,origin,supported⟩:=valid event record (List.mem_of_getElem? found)
    (by simp [Event.rawProxyFence?,kind])
  exact record.supported_bidirectional_not_tensormap point.thread supported mode permits

theorem bidirectional_generic_tensormap_impossible
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (base : Rel Nat) (byte : PhysicalByte) (x y : Nat)
    (generic : graph.memoryProxy x .generic) (tensormap : graph.memoryProxy y .tensormap) :
    ¬graph.bidirectionalProxyPreservedBase base byte x y := by
  rintro ⟨ax,ay,px,py,_,_,first,last,path⟩
  have left:=graph.memoryProxy_unique x px .generic first generic
  have right:=graph.memoryProxy_unique y py .tensormap last tensormap
  subst px;subst py
  rcases path with generic | block | source | destination | both
  · cases generic.2.2.1
  · cases block.2.1
  · cases source.1
  · obtain ⟨_,fence,switch,_⟩:=destination
    exact graph.no_bidirectional_tensormap_destination valid base byte fence y switch
  · obtain ⟨first,last,_,destination,_⟩:=both
    exact graph.no_bidirectional_tensormap_destination valid base byte last y destination

/-- Complete classification of ALL current integrated preservation branches
for generic-to-tensormap endpoints. API/bulk/copy/WGMMA/read-completion paths
cannot silently refresh descriptor input. No protocol is removed or weakened. -/
theorem generic_tensormap_preservedForBaseAndSync_iff
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (mbarriers : MBarrierMatching) (base synchronization : Rel Nat)
    (byte : PhysicalByte) (x y : Nat)
    (generic : graph.memoryProxy x .generic) (tensormap : graph.memoryProxy y .tensormap) :
    graph.wgmmaProxyPreservedForBaseAndSync mbarriers base synchronization byte x y ↔
      graph.directionalProxyPreservedBase
        base byte x y := by
  constructor
  · intro preserved
    rcases preserved with ordinary | bulk | group | copy | bulkWgmma | copyWgmma | wgmma | descriptor
    · rcases ordinary with (bidirectional | directional) | api
      · exact False.elim (graph.bidirectional_generic_tensormap_impossible valid _ byte x y
          generic tensormap bidirectional)
      · exact directional
      · obtain ⟨ax,ay,px,py,first,last,_,_,_,target,excluded,_⟩:=api
        exact False.elim (excluded (graph.memoryProxy_unique y py .tensormap target tensormap))
    · obtain ⟨wait,ax,ay,_,_,_,source,_⟩:=bulk
      have impossible:=graph.memoryProxy_unique x .generic .async generic source
      cases impossible
    · obtain ⟨wait,point,record,ax,ay,_,_,_,_,_,_,target,_⟩:=group
      have impossible:=graph.memoryProxy_unique y .generic .tensormap target tensormap
      cases impossible
    · obtain ⟨wait,ax,ay,_,_,_,_,target,_⟩:=copy
      have impossible:=graph.memoryProxy_unique y .generic .tensormap target tensormap
      cases impossible
    · obtain ⟨wait,operation,ax,ay,_,_,_,_,source,_⟩:=bulkWgmma
      have impossible:=graph.memoryProxy_unique x .generic .async generic source
      cases impossible
    · obtain ⟨wait,operation,fence,ax,ay,_,read,_⟩:=copyWgmma
      have impossible:=graph.memoryProxy_unique y .async .tensormap
        (graph.wgmmaReadOf_memoryProxy operation y read) tensormap
      cases impossible
    · obtain ⟨operation,wait,point,record,ax,ay,_,_,_,_,_,_,_,target,_⟩:=wgmma
      have impossible:=graph.memoryProxy_unique y .generic .tensormap target tensormap
      cases impossible
    · obtain ⟨wait,ax,ay,_,_,_,target,_⟩:=descriptor
      have impossible:=graph.memoryProxy_unique y .generic .tensormap target tensormap
      cases impossible
  · exact fun directional=>Or.inl (Or.inl (Or.inr directional))

/-- The final actual cause,including its Observation prefix,has only the
directional publication route for these endpoints. This is not an assertion
that the publication/alias protocol is already equivalent to the whole ISA. -/
theorem generic_tensormap_causeForBaseAndSync_iff
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (mbarriers : MBarrierMatching) (base synchronization : Rel Nat)
    (byte : PhysicalByte) (x y : Nat)
    (generic : graph.memoryProxy x .generic) (tensormap : graph.memoryProxy y .tensormap) :
    graph.wgmmaCauseForBaseAndSync mbarriers base synchronization byte x y ↔
      graph.directionalProxyPreservedBase
        base byte x y ∨
      ∃ middle,graph.toByteGraph.Observation graph.po x middle ∧
        graph.directionalProxyPreservedBase
          base byte middle y := by
  constructor
  · rintro (preserved | ⟨middle,observation,preserved⟩)
    · exact Or.inl ((graph.generic_tensormap_preservedForBaseAndSync_iff valid mbarriers base synchronization
        byte x y generic tensormap).mp preserved)
    · obtain ⟨first,firstFound⟩:=observation.endpoints.1
      obtain ⟨last,lastFound⟩:=observation.endpoints.2
      obtain ⟨actual,actualFound,actualProxy⟩:=generic
      have same:=Option.some.inj (actualFound.symm.trans firstFound)
      subst actual
      have middleProxy : graph.memoryProxy middle .generic :=
        ⟨last,lastFound,(observation.same_proxy first last firstFound lastFound).symm.trans actualProxy⟩
      exact Or.inr ⟨middle,observation,(graph.generic_tensormap_preservedForBaseAndSync_iff valid
        mbarriers base synchronization byte middle y middleProxy tensormap).mp preserved⟩
  · rintro (directional | ⟨middle,observation,directional⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inr directional)))
    · exact Or.inr ⟨middle,observation,Or.inl (Or.inl (Or.inr directional))⟩

/-- Even in the FINAL integrated cause,descriptor publication requires an
actual128-byte acquire covering the destination's real virtual byte. The
ordinary/API/implicit completion alternatives cannot bypass this range. -/
theorem generic_tensormap_causeForBaseAndSync_requires_acquire_range
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (mbarriers : MBarrierMatching) (base synchronization : Rel Nat)
    (byte : PhysicalByte) (x y : Nat)
    (generic : graph.memoryProxy x .generic) (tensormap : graph.memoryProxy y .tensormap)
    (cause : graph.wgmmaCauseForBaseAndSync mbarriers base synchronization byte x y) :
    ∃ acquire point fence range address,
      graph.proxyFence? acquire=some (point,fence) ∧ fence.mode=.acquire ∧
      fence.range=some range ∧ range.size=128 ∧ range.contains address ∧
      graph.accessesAddress y address byte ∧ graph.sameCTA acquire y := by
  have directional:= (graph.generic_tensormap_causeForBaseAndSync_iff valid mbarriers base synchronization
    byte x y generic tensormap).mp cause
  have extract (source : Nat)
      (path : graph.directionalProxyPreservedBase
        base byte source y) :
      ∃ acquire point fence range address,
        graph.proxyFence? acquire=some (point,fence) ∧ fence.mode=.acquire ∧
        fence.range=some range ∧ range.size=128 ∧ range.contains address ∧
        graph.accessesAddress y address byte ∧ graph.sameCTA acquire y := by
    obtain ⟨ax,ay,release,acquire,_,destination,_,_,fences,cta,_⟩:=path
    obtain ⟨rp,ap,rf,af,_,actual,mode,_,ranges,_,_,cover⟩:=fences
    obtain ⟨range,rangeFound,size⟩:=ranges.2
    refine ⟨acquire,ap,af,range,ay,actual,mode.2,rangeFound,size,?_,destination,cta⟩
    simpa only [ProxyFence.coversAddress,rangeFound] using cover.2
  rcases directional with path | ⟨middle,_,path⟩
  · exact extract x path
  · exact extract middle path

/-- Standalone specialization of the common base/synchronization theorem. -/
theorem generic_tensormap_preserved_iff
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (generic : graph.memoryProxy x .generic) (tensormap : graph.memoryProxy y .tensormap) :
    graph.wgmmaAwareProxyPreserved barriers mbarriers byte x y ↔
      graph.directionalProxyPreservedBase
        (graph.wgmmaAwareBaseCausality barriers mbarriers) byte x y  := by
  exact graph.generic_tensormap_preservedForBaseAndSync_iff valid mbarriers
    (graph.wgmmaAwareBaseCausality barriers mbarriers) graph.completionSW
    byte x y generic tensormap

theorem generic_tensormap_cause_iff
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (generic : graph.memoryProxy x .generic) (tensormap : graph.memoryProxy y .tensormap) :
    graph.wgmmaAwareCause barriers mbarriers byte x y ↔
      graph.directionalProxyPreservedBase
        (graph.wgmmaAwareBaseCausality barriers mbarriers) byte x y ∨
      ∃ middle,graph.toByteGraph.Observation graph.po x middle ∧
        graph.directionalProxyPreservedBase
          (graph.wgmmaAwareBaseCausality barriers mbarriers) byte middle y  := by
  exact graph.generic_tensormap_causeForBaseAndSync_iff valid mbarriers
    (graph.wgmmaAwareBaseCausality barriers mbarriers) graph.completionSW
    byte x y generic tensormap

theorem generic_tensormap_cause_requires_acquire_range
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (generic : graph.memoryProxy x .generic) (tensormap : graph.memoryProxy y .tensormap)
    (cause : graph.wgmmaAwareCause barriers mbarriers byte x y) :
    ∃ acquire point fence range address,
      graph.proxyFence? acquire=some (point,fence) ∧ fence.mode=.acquire ∧
      fence.range=some range ∧ range.size=128 ∧ range.contains address ∧
      graph.accessesAddress y address byte ∧ graph.sameCTA acquire y  := by
  exact graph.generic_tensormap_causeForBaseAndSync_requires_acquire_range valid mbarriers
    (graph.wgmmaAwareBaseCausality barriers mbarriers) graph.completionSW
    byte x y generic tensormap cause

#print axioms generic_tensormap_preserved_iff
#print axioms generic_tensormap_cause_iff
#print axioms generic_tensormap_cause_requires_acquire_range
end PTX.Model.ExecutionGraph

namespace PTX.Model.ConsistencyWitness
variable {kernel : KernelLaunch}

/-- Arbitrary actual candidates and witnesses supply record validity from the
same common run. No new CandidateConstraint,Pre or completion assumption. -/
theorem generic_tensormap_cause_requires_acquire_range
    (witness : ConsistencyWitness) (execution : ObservedExecution kernel)
    (byte : PhysicalByte) (x y : Nat)
    (generic : (witness.graph execution).memoryProxy x .generic)
    (tensormap : (witness.graph execution).memoryProxy y .tensormap)
    (cause : witness.cause execution byte x y) :
    ∃ acquire point fence range address,
      (witness.graph execution).proxyFence? acquire=some (point,fence) ∧ fence.mode=.acquire ∧
      fence.range=some range ∧ range.size=128 ∧ range.contains address ∧
      (witness.graph execution).accessesAddress y address byte ∧
      (witness.graph execution).sameCTA acquire y := by
  exact (witness.graph execution).generic_tensormap_cause_requires_acquire_range
    execution.events_proxy_fence_validity witness.barriers witness.mbarriers
    byte x y generic tensormap cause

#print axioms generic_tensormap_cause_requires_acquire_range
end PTX.Model.ConsistencyWitness
