import Tests.Execution.TensorMapHistory.ArbitraryDataReadCompletionProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- A real exit and completion boundary in the actual consumer snapshot.
No output/Oracle/polling value or numerical enumeration order is assumed. -/
theorem complete_trace_consumer_finish (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) :
    ∃ rounds exitId finish,(witness.graph (.stream trace memoryPlan)).event? exitId=
        some ⟨.program ⟨thread 1,12+2*rounds,0,0⟩,.threadExit⟩ ∧
      (witness.graph (.stream trace memoryPlan)).event? finish=some ⟨.boundary (geometry 1).launch,.boundary .kernelEnd⟩ := by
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
      have exitHere : (⟨.program ⟨thread 1,12+2*rounds,0,0⟩,.threadExit⟩ : Event SymbolicByte)∈consumer.events := by
        simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
        have member : (⟨.program ⟨thread 1,12+2*rounds,0,0⟩,.threadExit⟩ : Event SymbolicByte)∈consumer.execution.events := by
          rw [normal]
          simp [consumerSourceEvents]
        exact Or.inl (Or.inl (Or.inr member))
      have finishHere : (⟨.boundary (geometry 1).launch,.boundary .kernelEnd⟩ : Event SymbolicByte)∈consumer.events := by
        simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
        exact Or.inl (Or.inr rfl)
      obtain ⟨exitId,exitAt⟩:=List.mem_iff_getElem?.mp exitHere
      obtain ⟨finish,finishAt⟩:=List.mem_iff_getElem?.mp finishHere
      have lift (id : Nat) (event : Event SymbolicByte) (actual : consumer.events[id]?=some event) :
          (witness.graph (.stream trace memoryPlan)).event? (trace.offset 1+id)=some event := by
        obtain ⟨bound,value⟩:=List.getElem?_eq_some_iff.mp actual
        exact (memoryPlan.graph_event_at_stage trace witness.rf witness.co witness.sc 1
          ⟨_,consumer⟩ rfl ⟨id,bound⟩).trans (congrArg some value)
      exact ⟨rounds,trace.offset 1+exitId,trace.offset 1+finish,lift _ _ exitAt,lift _ _ finishAt⟩

/-- Every actual global Observer read of either snapshot is after the real
producer update on the byte it observes. The consumer path uses its actual
exit/API completion,not an artificial scalar-only regime or expected output. -/
theorem actual_observer_read_after_update (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (read : Nat) (grid : Fin 2) (site : GlobalObservationSite) (value : SymbolicByte)
    (byte : PhysicalByte) (written observed : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes 5 byte written)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read byte observed)
    (actual : (witness.graph (.stream trace memoryPlan)).event? read=some (observerEvent (geometry grid.val).launch site value)) :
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
  have generic : g.memoryProxy 5 .generic := by
    refine ⟨(replacement old).writeOperation (thread 0),?_,rfl⟩
    simp only [g,ExecutionGraph.memory?,updated,Option.bind_some,Event.memory?]
  have genericRead : g.memoryProxy read .generic := by
    refine ⟨⟨.observer (geometry grid.val).launch,.load,⟨.relaxed,some .sys,.generic⟩,some ⟨singletonFootprint site.address,fun _=>value⟩,none⟩,?_,rfl⟩
    simp only [g,ExecutionGraph.memory?,actual,Option.bind_some,observerEvent,Event.memory?]
  have writeExit : g.po 5 7 := by
    refine ⟨⟨thread 0,3,1,1⟩,⟨thread 0,5,0,0⟩,?_,?_,⟨rfl,Or.inl (by decide)⟩⟩
    · simp only [g,ExecutionGraph.programPoint,updated,Option.bind_some,Event.programPoint,EventOrigin.programPoint]
    · simp only [g,ExecutionGraph.programPoint,exited,Option.bind_some,Event.programPoint,EventOrigin.programPoint]
  have endSW : g.completionSW 7 8:=Or.inl ⟨_,_,⟨thread 0,5,0,0⟩,(geometry 0).launch,exited,finished,rfl,rfl,rfl,rfl,rfl⟩
  have after : witness.base (.stream trace memoryPlan) 8 read := by
    fin_cases grid
    · have observedSW : g.completionSW 8 read:=Or.inr (Or.inl
        ⟨_,_,(geometry 0).launch,site.address,finished,actual,rfl,rfl,rfl,⟨_,rfl⟩⟩)
      exact witness.stream_completion_into_base trace memoryPlan _ _ observedSW
    · obtain ⟨_,prefixData,api⟩:=complete_trace_consumer_prefix profile trace complete witness
      obtain ⟨rounds,exitId,finish,exitAt,finishAt⟩:=complete_trace_consumer_finish profile trace complete witness
      have startSW : g.completionSW start (start+1):=Or.inr (Or.inr (Or.inl
        ⟨_,_,⟨thread 1,0,0,0⟩,(geometry 1).launch,prefixData.boundaryStart,prefixData.threadStart,rfl,rfl,rfl,rfl,rfl⟩))
      have startExit : g.po (start+1) exitId := by
        refine ⟨⟨thread 1,0,0,0⟩,⟨thread 1,12+2*rounds,0,0⟩,?_,?_,⟨rfl,Or.inl (by change 0<12+2*rounds;omega)⟩⟩
        · simp only [g,start,ExecutionGraph.programPoint,prefixData.threadStart,Option.bind_some,Event.programPoint,EventOrigin.programPoint]
        · simp only [g,ExecutionGraph.programPoint,exitAt,Option.bind_some,Event.programPoint,EventOrigin.programPoint]
      have consumerSW : g.completionSW exitId finish:=Or.inl
        ⟨_,_,⟨thread 1,12+2*rounds,0,0⟩,(geometry 1).launch,exitAt,finishAt,rfl,rfl,rfl,rfl,rfl⟩
      have observedSW : g.completionSW finish read:=Or.inr (Or.inl
        ⟨_,_,(geometry 1).launch,site.address,finishAt,actual,rfl,rfl,rfl,⟨_,rfl⟩⟩)
      exact witness.stream_base_transitive trace memoryPlan (witness.actual_api_into_stream_base trace memoryPlan _ _ api)
        (witness.stream_base_transitive trace memoryPlan (witness.stream_completion_into_base trace memoryPlan _ _ startSW)
          (witness.stream_base_transitive trace memoryPlan (witness.stream_po_into_base trace memoryPlan _ _ startExit)
            (witness.stream_base_transitive trace memoryPlan (witness.stream_completion_into_base trace memoryPlan _ _ consumerSW)
              (witness.stream_completion_into_base trace memoryPlan _ _ observedSW))))
  exact witness.stream_completion_visibility trace memoryPlan byte 5 7 8 read writeAddress readAddress .generic .generic
    writer reader generic genericRead (by decide) (Or.inr (witness.stream_po_into_base trace memoryPlan _ _ writeExit)) endSW (Or.inr after)

#print axioms complete_trace_consumer_finish
#print axioms actual_observer_read_after_update
end PTX.Model.Tests.TensorMapHistory
