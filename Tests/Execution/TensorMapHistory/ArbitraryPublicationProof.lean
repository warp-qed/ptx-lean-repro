import Tests.Execution.TensorMapHistory.ArbitraryConsumerEventProof
import Common.Proof.Composition.SequentialTensorMapPublicationRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The actual explicit range covers ALL128 descriptor bytes in any complete
history. Unknown old/new maps and arbitrary Observer offsets remain free. -/
theorem arbitrary_descriptor_publication (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) (i : Fin 128) :
    witness.cause (.stream trace memoryPlan) ⟨0,i.val⟩ 5 (trace.offset 1+9) := by
  let g:=witness.graph (.stream trace memoryPlan)
  let start:=trace.offset 1
  obtain ⟨old,readEvent,writeEvent,_,writeLayout⟩:=complete_trace_producer_facets profile trace complete witness
  obtain ⟨map,prefixData,api⟩:=complete_trace_consumer_prefix profile trace complete witness
  obtain ⟨release,exited,finished⟩:=complete_trace_producer_release profile trace complete witness
  have mapped (stage grid : Nat) : memoryPlan.layout trace stage (memory grid).layout (descriptorSite i).address=some ⟨0,i.val⟩ := by
    unfold SequentialMemoryPlan.layout
    rw [descriptor_site_resolved]
    exact arbitrary_persistent_resolution trace stage ⟨0,i.val⟩ (by change 0<3;decide)
  have writer : g.accessesAddress 5 (descriptorSite i).address ⟨0,i.val⟩ := by
    refine ⟨?_,(replacement old).writeOperation (thread 0),descriptorAccess {old with base:=1024},?_,Or.inr rfl,?_⟩
    · rw [writeLayout];exact mapped 0 0
    · simp only [g,start,ExecutionGraph.memory?,writeEvent,Option.bind_some,Event.memory?]
    · exact (descriptorAccess {old with base:=1024}).footprint.at_mem i
  have reader : g.accessesAddress (start+9) (descriptorSite i).address ⟨0,i.val⟩ := by
    refine ⟨?_,⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,some (descriptorAccess map),none⟩,
      descriptorAccess map,?_,Or.inl rfl,?_⟩
    · rw [prefixData.readLayout];exact mapped 1 1
    · simp only [g,start,ExecutionGraph.memory?,prefixData.descriptorRead,Option.bind_some,consumerDescriptorEvent,Event.memory?]
    · exact (descriptorAccess map).footprint.at_mem i
  have generic : g.memoryProxy 5 .generic := by
    refine ⟨(replacement old).writeOperation (thread 0),?_,rfl⟩
    simp only [g,start,ExecutionGraph.memory?,writeEvent,Option.bind_some,Event.memory?]
  have tensormap : g.memoryProxy (start+9) .tensormap := by
    refine ⟨⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,some (descriptorAccess map),none⟩,?_,rfl⟩
    simp only [g,start,ExecutionGraph.memory?,prefixData.descriptorRead,Option.bind_some,consumerDescriptorEvent,Event.memory?]
  have fences : g.directionalProxyFences 6 (start+3) (descriptorSite i).address (descriptorSite i).address := by
    refine ⟨⟨thread 0,4,0,0⟩,⟨thread 1,2,0,0⟩,
      ⟨.generic,.tensormap,.release,some .gpu,.global 0,none⟩,
      ⟨.generic,.tensormap,.acquire,some .gpu,.global 0,some (descriptorAccess newMap).footprint⟩,
      ?_,?_,⟨rfl,rfl⟩,?_,?_,?_,?_⟩
    · simp only [g,start,ExecutionGraph.proxyFence?,release,releaseEvent]
    · simp only [g,start,ExecutionGraph.proxyFence?,prefixData.acquire,acquireEvent]
    · exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨rfl,(descriptorAccess newMap).footprint,rfl,rfl⟩
    · exact ⟨Or.inr ⟨.gpu,rfl,rfl⟩,Or.inr ⟨.gpu,rfl,rfl⟩⟩
    · exact ⟨⟨rfl,True.intro⟩,⟨rfl,(descriptorAccess newMap).footprint.at_mem i⟩⟩
  have sameCTA : g.sameCTA (start+3) (start+9) :=
    ⟨acquireEvent,consumerDescriptorEvent map,thread 1,thread 1,prefixData.acquire,
      prefixData.descriptorRead,rfl,rfl,rfl⟩
  have writeRelease : g.po 5 6 := by
    refine ⟨⟨thread 0,3,1,1⟩,⟨thread 0,4,0,0⟩,?_,?_,⟨rfl,Or.inl (by decide)⟩⟩
    · simp [g,start,ExecutionGraph.programPoint,writeEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [g,start,ExecutionGraph.programPoint,release,releaseEvent,Event.programPoint,EventOrigin.programPoint]
  have releaseExit : g.po 6 7 := by
    refine ⟨⟨thread 0,4,0,0⟩,⟨thread 0,5,0,0⟩,?_,?_,⟨rfl,Or.inl (by decide)⟩⟩
    · simp [g,start,ExecutionGraph.programPoint,release,releaseEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [g,start,ExecutionGraph.programPoint,exited,Event.programPoint,EventOrigin.programPoint]
  have endSW : g.completionSW 7 8 :=
    Or.inl ⟨_,_,⟨thread 0,5,0,0⟩,(geometry 0).launch,exited,finished,rfl,rfl,rfl,rfl,rfl⟩
  have startSW : g.completionSW start (start+1) :=
    Or.inr (Or.inr (Or.inl ⟨_,_,⟨thread 1,0,0,0⟩,(geometry 1).launch,
      prefixData.boundaryStart,prefixData.threadStart,rfl,rfl,rfl,rfl,rfl⟩))
  have startAcquire : g.po (start+1) (start+3) := by
    refine ⟨⟨thread 1,0,0,0⟩,⟨thread 1,2,0,0⟩,?_,?_,⟨rfl,Or.inl (by decide)⟩⟩
    · simp [g,start,ExecutionGraph.programPoint,prefixData.threadStart,Event.programPoint,EventOrigin.programPoint]
    · simp [g,start,ExecutionGraph.programPoint,prefixData.acquire,acquireEvent,Event.programPoint,EventOrigin.programPoint]
  have acquireIssue : g.po (start+3) (start+8) := by
    refine ⟨⟨thread 1,2,0,0⟩,⟨thread 1,6,1,0⟩,?_,?_,⟨rfl,Or.inl (by decide)⟩⟩
    · simp [g,start,ExecutionGraph.programPoint,prefixData.acquire,acquireEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [g,start,ExecutionGraph.programPoint,prefixData.descriptorIssue,descriptorIssueEvent,Event.programPoint,EventOrigin.programPoint]
  have issue : g.asyncIssue? (start+8)=some (⟨thread 1,6,1,0⟩,descriptorIssueRecord) := by
    simp only [g,start,ExecutionGraph.asyncIssue?,prefixData.descriptorIssue,descriptorIssueEvent]
  have issueData : g.asyncIssueOrder (start+8) (start+9) := by
    refine ⟨⟨⟨thread 1,6,1,0⟩,descriptorIssueRecord,consumerDescriptorEvent map,issue,prefixData.descriptorRead,rfl⟩,
      ?_,⟨thread 1,6,1,0⟩,descriptorIssueRecord,issue,by decide⟩
    simp only [g,start,ExecutionGraph.memory?,prefixData.descriptorRead,consumerDescriptorEvent,Event.memory?]
    rfl
  have dataBase : g.copyAwareBaseCausality witness.barriers witness.mbarriers (start+8) (start+9) :=
    Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl issueData)))))
  exact witness.stream_tensormap_publication trace memoryPlan ⟨0,i.val⟩ 5 6 8 start (start+3) (start+9)
    (descriptorSite i).address (descriptorSite i).address writer reader generic tensormap fences sameCTA
    (witness.stream_po_into_base trace memoryPlan 5 6 writeRelease)
    (witness.stream_base_transitive trace memoryPlan
      (witness.stream_po_into_base trace memoryPlan 6 7 releaseExit)
      (witness.stream_completion_into_base trace memoryPlan 7 8 endSW)) api
    (witness.stream_base_transitive trace memoryPlan
      (witness.stream_completion_into_base trace memoryPlan start (start+1) startSW)
      (witness.stream_po_into_base trace memoryPlan (start+1) (start+3) startAcquire)) (Or.inl rfl)
    (witness.stream_base_transitive trace memoryPlan
      (witness.stream_po_into_base trace memoryPlan (start+3) (start+8) acquireIssue)
      (witness.original_base_into_stream_base trace memoryPlan (start+8) (start+9)
        (g.copy_aware_base_subset_wgmma_base witness.barriers witness.mbarriers dataBase)))

#print axioms arbitrary_descriptor_publication
end PTX.Model.Tests.TensorMapHistory
