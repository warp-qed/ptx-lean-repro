import Kernels.MoEPipeline.HistoryObserverValueProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem actual_history_start_before_raw_read (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (w : ConsistencyWitness) (id : Nat) (located : SequentialLocatedEvent)
    (found : trace.locate id=some located) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads id byte value)
    (program : ∃ point,located.event.origin=.program point) :
    w.base (.stream trace historyMemoryPlan) (trace.offset located.stage) id := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have snapshotFound:=trace.locate_snapshot id located found
  have snapshotMember : located.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨located.stage,snapshotFound⟩
  have admitted:=(actual_snapshot_admitted cfg profile valid trace located.snapshot snapshotMember).instructions
  let context:=actual_history_graph_context cfg profile trace located.snapshot snapshotMember
  obtain ⟨operation,record,access,readingFacet,_⟩:=reading
  change graph.memory? id=some operation at record
  have eventFound : graph.event? id=some located.event := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? id=some located.event
    rw [historyMemoryPlan.graph_event,found];rfl
  have actualRecord : located.event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,eventFound,Option.bind_some] using record
  rcases actual_located_memory_regime cfg profile trace w.rf w.co w.sc id located found operation actualRecord with
      ⟨_,_,thread,point,origin,owner,_,threadMember⟩ | ⟨site,_,observerKind,rfl⟩
  · obtain ⟨actualPoint,actualOrigin,_,positive⟩:=ScalarMemoryRegime.run_memory_after_start
      located.snapshot.kernel thread (located.snapshot.observed.execution.oracle thread)
      (located.snapshot.observed.execution.steps thread) admitted context.accepted
      located.event operation threadMember actualRecord
    have pointSame : point=actualPoint := EventOrigin.program.inj (origin.symm.trans actualOrigin)
    rw [←pointSame] at positive
    have threadStartMember :
        (⟨.program ⟨located.snapshot.kernel.geometry.threadId thread,0,0,0⟩,.threadStart⟩ : Event SymbolicByte)∈
          located.snapshot.observed.execution.threadEvents thread :=
      MachineState.run_initial_thread_start located.snapshot.kernel thread
        (located.snapshot.observed.execution.oracle thread) (located.snapshot.observed.execution.steps thread) admitted
    have observedMember:=ScalarMemoryRegime.raw_event_in_observed located.snapshot.kernel context
      located.snapshot.observed _ ((located.snapshot.observed.execution.event_mem _).mpr ⟨thread,threadStartMember⟩)
    obtain ⟨threadStartLocal,threadStartFound⟩:=List.mem_iff_getElem?.mp observedMember
    have threadStartData:=List.getElem?_eq_some_iff.mp threadStartFound
    let threadStartCoord : Fin located.snapshot.events.length:=⟨threadStartLocal,threadStartData.1⟩
    let threadStart:=trace.offset located.stage+threadStartLocal
    have threadStartEvent : graph.event? threadStart=some
        ⟨.program ⟨located.snapshot.kernel.geometry.threadId thread,0,0,0⟩,.threadStart⟩ := by
      change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? (trace.offset located.stage+threadStartCoord.val)=_
      rw [historyMemoryPlan.graph_event_at_stage trace w.rf w.co w.sc located.stage located.snapshot snapshotFound threadStartCoord]
      exact congrArg some threadStartData.2
    have startFound:=SequentialTrace.observed_start located.snapshot.observed
    have startData:=List.getElem?_eq_some_iff.mp startFound
    let startCoord : Fin located.snapshot.events.length:=⟨0,startData.1⟩
    have startValue : located.snapshot.events[0]'startCoord.isLt=
        ⟨.boundary located.snapshot.launch,.boundary .kernelStart⟩ := startData.2
    have startEvent : graph.event? (trace.offset located.stage)=some
        ⟨.boundary located.snapshot.launch,.boundary .kernelStart⟩ := by
      change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? (trace.offset located.stage)=_
      simpa only [startCoord,Nat.add_zero,startValue] using
        historyMemoryPlan.graph_event_at_stage trace w.rf w.co w.sc located.stage located.snapshot snapshotFound startCoord
    have launched : graph.completionSW (trace.offset located.stage) threadStart :=
      Or.inr (Or.inr (Or.inl ⟨_,_,_,located.snapshot.launch,startEvent,threadStartEvent,rfl,rfl,rfl,rfl,
        LaunchGeometry.threadId_launch located.snapshot.kernel.geometry thread⟩))
    have po : graph.po threadStart id := by
      refine ⟨⟨located.snapshot.kernel.geometry.threadId thread,0,0,0⟩,point,?_,?_,owner.symm,Or.inl positive⟩
      · simp [ExecutionGraph.programPoint,threadStartEvent,Event.programPoint,EventOrigin.programPoint]
      · simp [ExecutionGraph.programPoint,eventFound,Event.programPoint,origin,EventOrigin.programPoint]
    exact w.stream_base_transitive trace historyMemoryPlan
      (w.stream_completion_into_base trace historyMemoryPlan _ _ launched)
      (w.stream_po_into_base trace historyMemoryPlan _ _ po)
  · obtain ⟨point,origin⟩:=program
    rw [observerKind] at origin
    cases origin

theorem actual_history_raw_read_before_end (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (write : Nat) (writer : SequentialLocatedEvent)
    (found : trace.locate write=some writer) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads write byte value)
    (program : ∃ point,writer.event.origin=.program point) :
    ∃ exit,w.base (.stream trace historyMemoryPlan) write exit ∧
      (w.graph (.stream trace historyMemoryPlan)).completionSW exit
        (trace.offset writer.stage+(1+writer.snapshot.observed.execution.events.length)) := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have snapshotFound:=trace.locate_snapshot write writer found
  have member : writer.snapshot∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨writer.stage,snapshotFound⟩
  have done:=trace.snapshot_complete writer.snapshot member complete
  let context:=actual_history_graph_context cfg profile trace writer.snapshot member
  have eventFound : graph.event? write=some writer.event := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? write=some writer.event
    rw [historyMemoryPlan.graph_event,found];rfl
  obtain ⟨operation,record,access,readingFacet,_⟩:=reading
  change graph.memory? write=some operation at record
  have actualRecord : writer.event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,eventFound,Option.bind_some] using record
  rcases actual_located_memory_regime cfg profile trace w.rf w.co w.sc write writer found operation actualRecord with
      ⟨_,_,thread,point,origin,owner,before,_⟩ | ⟨site,_,observerKind,rfl⟩
  · obtain ⟨exitLocal,exitFound⟩:=ScalarMemoryRegime.complete_exit_event writer.snapshot.kernel context
      writer.snapshot.observed done w.rf w.co w.sc thread
    have exitData:=List.getElem?_eq_some_iff.mp exitFound
    let exitCoord : Fin writer.snapshot.events.length:=⟨exitLocal,exitData.1⟩
    let exit:=trace.offset writer.stage+exitLocal
    have exitEvent : graph.event? exit=some
        ⟨.program ⟨writer.snapshot.kernel.geometry.threadId thread,
          ScalarMemoryRegime.retiredClock (writer.snapshot.observed.execution.finalState thread),0,0⟩,.threadExit⟩ := by
      change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? (trace.offset writer.stage+exitCoord.val)=_
      rw [historyMemoryPlan.graph_event_at_stage trace w.rf w.co w.sc writer.stage writer.snapshot snapshotFound exitCoord]
      exact congrArg some exitData.2
    have endFound:=SequentialTrace.observed_finish writer.snapshot.observed
    have endData:=List.getElem?_eq_some_iff.mp endFound
    let endCoord : Fin writer.snapshot.events.length:=⟨1+writer.snapshot.observed.execution.events.length,endData.1⟩
    have endEvent : graph.event? (trace.offset writer.stage+endCoord.val)=some
        ⟨.boundary writer.snapshot.launch,.boundary .kernelEnd⟩ := by
      change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? (trace.offset writer.stage+endCoord.val)=_
      rw [historyMemoryPlan.graph_event_at_stage trace w.rf w.co w.sc writer.stage writer.snapshot snapshotFound endCoord]
      exact congrArg some endData.2
    have po : graph.po write exit := by
      refine ⟨point,⟨writer.snapshot.kernel.geometry.threadId thread,
        ScalarMemoryRegime.retiredClock (writer.snapshot.observed.execution.finalState thread),0,0⟩,?_,?_,owner,Or.inl before⟩
      · simp [ExecutionGraph.programPoint,eventFound,Event.programPoint,origin,EventOrigin.programPoint]
      · simp [ExecutionGraph.programPoint,exitEvent,Event.programPoint,EventOrigin.programPoint]
    exact ⟨exit,w.stream_po_into_base trace historyMemoryPlan _ _ po,
      Or.inl ⟨_,_,_,writer.snapshot.launch,exitEvent,endEvent,rfl,rfl,rfl,rfl,
        LaunchGeometry.threadId_launch writer.snapshot.kernel.geometry thread⟩⟩
  · obtain ⟨point,origin⟩:=program
    rw [observerKind] at origin
    cases origin

/-- Actual scalar accesses in different launches are ordered through real
completion/API/start paths. The byte/proxy endpoint rule remains unchanged;
only base paths are composed transitively. -/
theorem actual_history_earlier_write_cause_to_raw_read (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness) (write read : Nat)
    (writer reader : SequentialLocatedEvent)
    (writeFound : trace.locate write=some writer) (readFound : trace.locate read=some reader)
    (earlier : writer.stage<reader.stage) (byte : PhysicalByte) (value readValue : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write byte value)
    (reading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read byte readValue)
    (program : ∃ point,reader.event.origin=.program point) :
    w.cause (.stream trace historyMemoryPlan) byte write read := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have plan:=(actual_sequential_plan cfg profile valid).control_plan
  have writerSnapshot:=trace.locate_snapshot write writer writeFound
  have readerSnapshot:=trace.locate_snapshot read reader readFound
  have readerBound:=(List.getElem?_eq_some_iff.mp readerSnapshot).1
  have finishToStart:=w.stream_scalar_finish_before_later_start trace historyMemoryPlan plan
    (actual_snapshot_admitted cfg profile valid trace) (actual_history_graph_context cfg profile trace)
    complete writer.stage reader.stage writer.snapshot writerSnapshot earlier readerBound
  have startToRead:=actual_history_start_before_raw_read cfg profile valid trace w
    read reader readFound byte readValue reading program
  have after:=w.stream_base_transitive trace historyMemoryPlan finishToStart startToRead
  obtain ⟨exit,before,completion⟩:=actual_history_write_before_end cfg profile trace complete w
    write writer writeFound byte value written
  obtain ⟨sourceOperation,sourceRecord,sourceAccess,sourceSelected,sourceAddress,sourceValue,sourceLayout⟩:=written
  obtain ⟨destinationOperation,destinationRecord,destinationAccess,destinationSelected,destinationAddress,destinationValue,destinationLayout⟩:=reading
  change graph.memory? write=some sourceOperation at sourceRecord
  change graph.memory? read=some destinationOperation at destinationRecord
  have sourceContains : sourceAccess.footprint.contains sourceAddress := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at sourceValue
  have destinationContains : destinationAccess.footprint.contains destinationAddress := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at destinationValue
  have sourceProxy : graph.memoryProxy write .generic :=
    ⟨sourceOperation,sourceRecord,actual_history_memory_proxy_generic cfg profile trace w.rf w.co w.sc write sourceOperation sourceRecord⟩
  have destinationProxy : graph.memoryProxy read .generic :=
    ⟨destinationOperation,destinationRecord,actual_history_memory_proxy_generic cfg profile trace w.rf w.co w.sc read destinationOperation destinationRecord⟩
  exact w.stream_completion_visibility trace historyMemoryPlan byte write exit
    (trace.offset writer.stage+(1+writer.snapshot.observed.execution.events.length)) read
    sourceAddress destinationAddress .generic .generic
    ⟨sourceLayout,sourceOperation,sourceAccess,sourceRecord,Or.inr sourceSelected,sourceContains⟩
    ⟨destinationLayout,destinationOperation,destinationAccess,destinationRecord,Or.inl destinationSelected,destinationContains⟩
    sourceProxy destinationProxy (by decide) (Or.inr before) completion (Or.inr after)

theorem actual_history_raw_read_cause_to_later_write (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness) (read write : Nat)
    (reader writer : SequentialLocatedEvent)
    (readFound : trace.locate read=some reader) (writeFound : trace.locate write=some writer)
    (earlier : reader.stage<writer.stage) (byte : PhysicalByte) (readValue value : SymbolicByte)
    (reading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read byte readValue)
    (program : ∃ point,reader.event.origin=.program point)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write byte value) :
    w.cause (.stream trace historyMemoryPlan) byte read write := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have plan:=(actual_sequential_plan cfg profile valid).control_plan
  have readerSnapshot:=trace.locate_snapshot read reader readFound
  have writerSnapshot:=trace.locate_snapshot write writer writeFound
  have writerBound:=(List.getElem?_eq_some_iff.mp writerSnapshot).1
  have finishToStart:=w.stream_scalar_finish_before_later_start trace historyMemoryPlan plan
    (actual_snapshot_admitted cfg profile valid trace) (actual_history_graph_context cfg profile trace)
    complete reader.stage writer.stage reader.snapshot readerSnapshot earlier writerBound
  have startToWrite:=actual_history_start_before_write cfg profile valid trace w
    write writer writeFound byte value written
  have after:=w.stream_base_transitive trace historyMemoryPlan finishToStart startToWrite
  obtain ⟨exit,before,completion⟩:=actual_history_raw_read_before_end cfg profile trace complete w
    read reader readFound byte readValue reading program
  obtain ⟨sourceOperation,sourceRecord,sourceAccess,sourceSelected,sourceAddress,sourceValue,sourceLayout⟩:=reading
  obtain ⟨destinationOperation,destinationRecord,destinationAccess,destinationSelected,destinationAddress,destinationValue,destinationLayout⟩:=written
  change graph.memory? read=some sourceOperation at sourceRecord
  change graph.memory? write=some destinationOperation at destinationRecord
  have sourceContains : sourceAccess.footprint.contains sourceAddress := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at sourceValue
  have destinationContains : destinationAccess.footprint.contains destinationAddress := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at destinationValue
  have sourceProxy : graph.memoryProxy read .generic :=
    ⟨sourceOperation,sourceRecord,actual_history_memory_proxy_generic cfg profile trace w.rf w.co w.sc read sourceOperation sourceRecord⟩
  have destinationProxy : graph.memoryProxy write .generic :=
    ⟨destinationOperation,destinationRecord,actual_history_memory_proxy_generic cfg profile trace w.rf w.co w.sc write destinationOperation destinationRecord⟩
  exact w.stream_completion_visibility trace historyMemoryPlan byte read exit
    (trace.offset reader.stage+(1+reader.snapshot.observed.execution.events.length)) write
    sourceAddress destinationAddress .generic .generic
    ⟨sourceLayout,sourceOperation,sourceAccess,sourceRecord,Or.inl sourceSelected,sourceContains⟩
    ⟨destinationLayout,destinationOperation,destinationAccess,destinationRecord,Or.inr destinationSelected,destinationContains⟩
    sourceProxy destinationProxy (by decide) (Or.inr before) completion (Or.inr after)

#print axioms actual_history_start_before_raw_read
#print axioms actual_history_raw_read_before_end
#print axioms actual_history_earlier_write_cause_to_raw_read
#print axioms actual_history_raw_read_cause_to_later_write
end MoEPipeline
