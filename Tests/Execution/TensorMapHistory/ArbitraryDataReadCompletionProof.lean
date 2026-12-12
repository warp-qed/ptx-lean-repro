import Tests.Execution.TensorMapHistory.ArbitraryGlobalReadSourceProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual data issue of ANY complete consumer,at the real preceding
Observer-domain offset. Its descriptor and byte count remain unknown. -/
theorem complete_trace_consumer_data_issue (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) :
    ∃ map : TensorMap2D,(witness.graph (.stream trace memoryPlan)).event? (trace.offset 1+7)=
      some ⟨.program ⟨thread 1,6,0,0⟩,.asyncIssue ⟨⟨thread 1,6,0⟩,.mbarrier barrierAddress map.transferBytes⟩⟩ := by
  cases trace with
  | cons producer tail=>
    cases tail with
    | cons consumer remaining=>
      cases remaining
      let trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final:=
        SequentialTrace.cons producer (SequentialTrace.cons consumer (SequentialTrace.nil final))
      obtain ⟨map,effects,query,rounds,access0,access1,_,_,_,_,_,_,events,_⟩:=
        completed_consumer_candidate_source profile _ consumer.execution complete.2.1
      have normal : consumer.execution.events=consumerSourceEvents map effects rounds access0 access1:=events
      have actual : consumer.events[7]?=
          some ⟨.program ⟨thread 1,6,0,0⟩,.asyncIssue ⟨⟨thread 1,6,0⟩,.mbarrier barrierAddress map.transferBytes⟩⟩ := by
        change ([_]++consumer.execution.events++[_]++consumer.observerEvents)[7]?=_
        rw [normal]
        rfl
      obtain ⟨bound,value⟩:=List.getElem?_eq_some_iff.mp actual
      exact ⟨map,(memoryPlan.graph_event_at_stage trace witness.rf witness.co witness.sc 1
        ⟨_,consumer⟩ rfl ⟨7,bound⟩).trans (congrArg some value)⟩

/-- The real producer completion/API boundary orders its update before an
actual consumer TMA DATA read,even if the unknown map targets the descriptor
allocation itself. The tensormap-proxy exception is preserved. -/
theorem actual_data_read_after_update (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (read : Nat) (event : Event SymbolicByte) (byte : PhysicalByte) (written observed : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes 5 byte written)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read byte observed)
    (actual : (witness.graph (.stream trace memoryPlan)).event? read=some event)
    (identity : event.origin.asyncIdentity?=some ⟨thread 1,6,0⟩)
    (proxy : (witness.graph (.stream trace memoryPlan)).memoryProxy read .async) :
    witness.cause (.stream trace memoryPlan) byte 5 read := by
  let g:=witness.graph (.stream trace memoryPlan)
  let start:=trace.offset 1
  obtain ⟨writeOp,writeFound,writeAccess,writeFacet,writeAddress,writePayload,writeMapped⟩:=writing
  obtain ⟨readOp,readFound,readAccess,readFacet,readAddress,readPayload,readMapped⟩:=reading
  change g.memory? 5=some writeOp at writeFound
  change g.memory? read=some readOp at readFound
  have writeInside : writeAccess.footprint.contains writeAddress := by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at writePayload
  have readInside : readAccess.footprint.contains readAddress := by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at readPayload
  have writer : g.accessesAddress 5 writeAddress byte:=⟨writeMapped,writeOp,writeAccess,writeFound,Or.inr writeFacet,writeInside⟩
  have reader : g.accessesAddress read readAddress byte:=⟨readMapped,readOp,readAccess,readFound,Or.inl readFacet,readInside⟩
  obtain ⟨old,_,updated,_⟩:=complete_trace_producer_facets profile trace complete witness
  obtain ⟨_,exited,finished⟩:=complete_trace_producer_release profile trace complete witness
  obtain ⟨_,prefixData,api⟩:=complete_trace_consumer_prefix profile trace complete witness
  obtain ⟨map,issued⟩:=complete_trace_consumer_data_issue profile trace complete witness
  have generic : g.memoryProxy 5 .generic := by
    refine ⟨(replacement old).writeOperation (thread 0),?_,rfl⟩
    simp only [g,ExecutionGraph.memory?,updated,Option.bind_some,Event.memory?]
  have writeExit : g.po 5 7 := by
    refine ⟨⟨thread 0,3,1,1⟩,⟨thread 0,5,0,0⟩,?_,?_,⟨rfl,Or.inl (by decide)⟩⟩
    · simp only [g,ExecutionGraph.programPoint,updated,Option.bind_some,Event.programPoint,EventOrigin.programPoint]
    · simp only [g,ExecutionGraph.programPoint,exited,Option.bind_some,Event.programPoint,EventOrigin.programPoint]
  have endSW : g.completionSW 7 8:=Or.inl ⟨_,_,⟨thread 0,5,0,0⟩,(geometry 0).launch,exited,finished,rfl,rfl,rfl,rfl,rfl⟩
  have startSW : g.completionSW start (start+1):=Or.inr (Or.inr (Or.inl
    ⟨_,_,⟨thread 1,0,0,0⟩,(geometry 1).launch,prefixData.boundaryStart,prefixData.threadStart,rfl,rfl,rfl,rfl,rfl⟩))
  have startIssue : g.po (start+1) (start+7) := by
    refine ⟨⟨thread 1,0,0,0⟩,⟨thread 1,6,0,0⟩,?_,?_,⟨rfl,Or.inl (by decide)⟩⟩
    · simp only [g,start,ExecutionGraph.programPoint,prefixData.threadStart,Option.bind_some,Event.programPoint,EventOrigin.programPoint]
    · simp only [g,start,ExecutionGraph.programPoint,issued,Option.bind_some,Event.programPoint,EventOrigin.programPoint]
  have issue : g.asyncIssue? (start+7)=some (⟨thread 1,6,0,0⟩,⟨⟨thread 1,6,0⟩,.mbarrier barrierAddress map.transferBytes⟩) := by
    simp only [g,start,ExecutionGraph.asyncIssue?,issued]
  have data : g.asyncIssueOrder (start+7) read := by
    exact ⟨⟨_,_,event,issue,actual,identity⟩,by rw [readFound];rfl,_,_,issue,by intro impossible;cases impossible⟩
  have dataBase : g.copyAwareBaseCausality witness.barriers witness.mbarriers (start+7) read:=
    Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl data)))))
  have after : witness.base (.stream trace memoryPlan) 8 read:=
    witness.stream_base_transitive trace memoryPlan (witness.actual_api_into_stream_base trace memoryPlan _ _ api)
      (witness.stream_base_transitive trace memoryPlan (witness.stream_completion_into_base trace memoryPlan _ _ startSW)
        (witness.stream_base_transitive trace memoryPlan (witness.stream_po_into_base trace memoryPlan _ _ startIssue)
          (witness.original_base_into_stream_base trace memoryPlan _ _
            (g.copy_aware_base_subset_wgmma_base witness.barriers witness.mbarriers dataBase))))
  exact witness.stream_completion_visibility trace memoryPlan byte 5 7 8 read writeAddress readAddress .generic .async
    writer reader generic proxy (by decide) (Or.inr (witness.stream_po_into_base trace memoryPlan _ _ writeExit)) endSW (Or.inr after)

#print axioms complete_trace_consumer_data_issue
#print axioms actual_data_read_after_update
end PTX.Model.Tests.TensorMapHistory
