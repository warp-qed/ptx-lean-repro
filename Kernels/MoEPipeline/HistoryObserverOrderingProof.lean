import Common.Proof.Execution.Memory.ScalarMemoryStartRules
import Kernels.MoEPipeline.HistoryMemoryRegimeProof
import Common.Proof.Composition.SequentialMemoryOrderingRules

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- A real store precedes its own completed stage's actual Observer on the
same persistent byte. All event identities are reindexed from the actual
snapshot. No local Consistent,memory applicability guard or Pre is assumed. -/
theorem actual_history_write_cause_to_own_observer (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (write read : Nat)
    (writer observer : SequentialLocatedEvent)
    (writeFound : trace.locate write=some writer) (readFound : trace.locate read=some observer)
    (sameStage : writer.stage=observer.stage)
    (site : GlobalObservationSite) (siteMember : site∈observer.snapshot.observed.domain.sites)
    (observerKind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical))
    (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write site.physical value) :
    w.cause (.stream trace historyMemoryPlan) site.physical write read := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have writerSnapshot:=trace.locate_snapshot write writer writeFound
  have observerSnapshot:=trace.locate_snapshot read observer readFound
  rw [←sameStage] at observerSnapshot
  have snapshotSame : observer.snapshot=writer.snapshot :=
    Option.some.inj (observerSnapshot.symm.trans writerSnapshot)
  rw [snapshotSame] at siteMember observerKind
  have snapshotMember : writer.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨writer.stage,writerSnapshot⟩
  have snapshotComplete:=trace.snapshot_complete writer.snapshot snapshotMember complete
  let context:=actual_history_graph_context cfg profile trace writer.snapshot snapshotMember
  have writerEvent : graph.event? write=some writer.event := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? write=some writer.event
    rw [historyMemoryPlan.graph_event,writeFound];rfl
  have readerEvent : graph.event? read=some observer.event := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? read=some observer.event
    rw [historyMemoryPlan.graph_event,readFound];rfl
  rw [observerKind] at readerEvent
  obtain ⟨operation,record,access,writing,address,valueAt,layout⟩:=written
  change graph.memory? write=some operation at record
  have actualRecord : writer.event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,writerEvent,Option.bind_some] using record
  rcases actual_located_memory_regime cfg profile trace w.rf w.co w.sc write writer writeFound operation actualRecord with
      ⟨_,_,thread,point,origin,owner,before,_⟩ | ⟨_,_,_,rfl⟩
  · obtain ⟨exitLocal,exitFound⟩:=ScalarMemoryRegime.complete_exit_event writer.snapshot.kernel context
      writer.snapshot.observed snapshotComplete w.rf w.co w.sc thread
    have exitData:=List.getElem?_eq_some_iff.mp exitFound
    let exitCoord : Fin writer.snapshot.events.length:=⟨exitLocal,exitData.1⟩
    let exit:=trace.offset writer.stage+exitLocal
    have exitEvent : graph.event? exit=some
        ⟨.program ⟨writer.snapshot.kernel.geometry.threadId thread,
          ScalarMemoryRegime.retiredClock (writer.snapshot.observed.execution.finalState thread),0,0⟩,.threadExit⟩ := by
      change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? (trace.offset writer.stage+exitCoord.val)=_
      rw [historyMemoryPlan.graph_event_at_stage trace w.rf w.co w.sc writer.stage writer.snapshot writerSnapshot exitCoord]
      exact congrArg some exitData.2
    have finishFound:=SequentialTrace.observed_finish writer.snapshot.observed
    have finishData:=List.getElem?_eq_some_iff.mp finishFound
    let finishCoord : Fin writer.snapshot.events.length:=⟨1+writer.snapshot.observed.execution.events.length,finishData.1⟩
    let finish:=trace.offset writer.stage+finishCoord.val
    have finishEvent : graph.event? finish=some
        ⟨.boundary writer.snapshot.launch,.boundary .kernelEnd⟩ := by
      change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? finish=_
      rw [historyMemoryPlan.graph_event_at_stage trace w.rf w.co w.sc writer.stage writer.snapshot writerSnapshot finishCoord]
      exact congrArg some finishData.2
    have po : graph.po write exit := by
      refine ⟨point,⟨writer.snapshot.kernel.geometry.threadId thread,
        ScalarMemoryRegime.retiredClock (writer.snapshot.observed.execution.finalState thread),0,0⟩,?_,?_,owner,Or.inl before⟩
      · simp [ExecutionGraph.programPoint,writerEvent,Event.programPoint,origin,EventOrigin.programPoint]
      · simp [ExecutionGraph.programPoint,exitEvent,Event.programPoint,EventOrigin.programPoint]
    have done : graph.completionSW exit finish :=
      Or.inl ⟨_,_,_,writer.snapshot.launch,exitEvent,finishEvent,rfl,rfl,rfl,rfl,
        LaunchGeometry.threadId_launch writer.snapshot.kernel.geometry thread⟩
    have observed : graph.completionSW finish read :=
      Or.inr (Or.inl ⟨_,_,writer.snapshot.launch,site.address,finishEvent,readerEvent,rfl,rfl,rfl,⟨_,rfl⟩⟩)
    have observerMemory : graph.memory? read=some
        ⟨.observer writer.snapshot.launch,.load,⟨.relaxed,some .sys,.generic⟩,
          some ⟨singletonFootprint site.address,fun _=>writer.snapshot.observed.observed site.physical⟩,none⟩ := by
      simp [ExecutionGraph.memory?,readerEvent,observerEvent,Event.memory?]
    have contains : access.footprint.contains address := by
      by_contra absent
      simp [MemoryAccess.atAddress,absent] at valueAt
    have sourceAccess : graph.accessesAddress write address site.physical :=
      ⟨layout,operation,access,record,Or.inr writing,contains⟩
    have siteMapped : observer.layout site.address=some site.physical := by
      change observer.snapshot.kernel.memory.layout site.address=some site.physical
      rw [snapshotSame]
      exact writer.snapshot.observed.domain.resolved site siteMember
    have notParameter : site.physical.allocation≠3 := by
      obtain ⟨device,space⟩:=writer.snapshot.observed.domain.global site siteMember
      rcases actual_history_address cfg profile trace read observer readFound site.address site.physical siteMapped with
          ⟨parameter,_⟩ | ⟨_,persistent⟩
      · have impossible:=parameter.symm.trans space;cases impossible
      · exact persistent
    have storage:=actual_history_storage cfg profile trace read observer readFound site.address site.physical siteMapped
    have normal : historyMemoryPlan.resolve trace observer.stage site.physical=some site.physical := by
      simpa only [ite_eq_right notParameter] using actual_storage_resolve_eq trace read observer readFound site.physical storage
    have siteLayout : graph.layoutAt read site.address=some site.physical := by
      change (historyMemoryPlan.graph trace w.rf w.co w.sc).layoutAt read site.address=some site.physical
      rw [historyMemoryPlan.graph_layoutAt trace w.rf w.co w.sc read observer readFound]
      simpa only [SequentialMemoryPlan.layout,siteMapped,Option.bind_some] using normal
    have destinationAccess : graph.accessesAddress read site.address site.physical :=
      ⟨siteLayout,_,⟨singletonFootprint site.address,fun _=>writer.snapshot.observed.observed site.physical⟩,
        observerMemory,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
    exact w.stream_completion_visibility trace historyMemoryPlan site.physical write exit finish read
      address site.address .generic .generic sourceAccess destinationAccess
      ⟨operation,record,actual_history_memory_proxy_generic cfg profile trace w.rf w.co w.sc write operation record⟩
      ⟨_,observerMemory,rfl⟩ (by decide)
      (Or.inr (w.stream_po_into_base trace historyMemoryPlan write exit po)) done
      (Or.inr (w.stream_completion_into_base trace historyMemoryPlan finish read observed))
  · cases writing

/-- Every real MoE store follows its own real kernelStart in the computed
stream base. The intervening threadStart and positive dynamic instruction
clock are derived from the actual interpreter,even for finite faulted runs. -/
theorem actual_history_start_before_write (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (w : ConsistencyWitness) (id : Nat) (located : SequentialLocatedEvent)
    (found : trace.locate id=some located) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes id byte value) :
    w.base (.stream trace historyMemoryPlan) (trace.offset located.stage) id := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have snapshotFound:=trace.locate_snapshot id located found
  have snapshotMember : located.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨located.stage,snapshotFound⟩
  have admitted:=(actual_snapshot_admitted cfg profile valid trace located.snapshot snapshotMember).instructions
  let context:=actual_history_graph_context cfg profile trace located.snapshot snapshotMember
  obtain ⟨operation,record,access,writing,_⟩:=written
  change graph.memory? id=some operation at record
  have eventFound : graph.event? id=some located.event := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? id=some located.event
    rw [historyMemoryPlan.graph_event,found];rfl
  have actualRecord : located.event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,eventFound,Option.bind_some] using record
  rcases actual_located_memory_regime cfg profile trace w.rf w.co w.sc id located found operation actualRecord with
      ⟨_,_,thread,point,origin,owner,_,threadMember⟩ | ⟨_,_,_,rfl⟩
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
  · cases writing

/-- Actual MoE Observer sites keep their original persistent byte under the
history realization. This is a layout/access fact,not an output-value law. -/
theorem actual_history_observer_access (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) (w : ConsistencyWitness)
    (read : Nat) (observer : SequentialLocatedEvent) (found : trace.locate read=some observer)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical)) :
    (w.graph (.stream trace historyMemoryPlan)).accessesAddress read site.address site.physical ∧
      (w.graph (.stream trace historyMemoryPlan)).memoryProxy read .generic := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have mapped : observer.layout site.address=some site.physical :=
    observer.snapshot.observed.domain.resolved site member
  have notParameter : site.physical.allocation≠3 := by
    obtain ⟨device,space⟩:=observer.snapshot.observed.domain.global site member
    rcases actual_history_address cfg profile trace read observer found site.address site.physical mapped with
        ⟨parameter,_⟩ | ⟨_,persistent⟩
    · have impossible:=parameter.symm.trans space;cases impossible
    · exact persistent
  have storage:=actual_history_storage cfg profile trace read observer found site.address site.physical mapped
  have normal : historyMemoryPlan.resolve trace observer.stage site.physical=some site.physical := by
    simpa only [ite_eq_right notParameter] using actual_storage_resolve_eq trace read observer found site.physical storage
  have siteLayout : graph.layoutAt read site.address=some site.physical := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).layoutAt read site.address=some site.physical
    rw [historyMemoryPlan.graph_layoutAt trace w.rf w.co w.sc read observer found]
    simpa only [SequentialMemoryPlan.layout,mapped,Option.bind_some] using normal
  have event : graph.event? read=some (observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical)) := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? read=_
    rw [historyMemoryPlan.graph_event,found]
    exact congrArg some kind
  have record : graph.memory? read=some
      ⟨.observer observer.snapshot.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>observer.snapshot.observed.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,event,observerEvent,Event.memory?]
  exact ⟨⟨siteLayout,_,⟨singletonFootprint site.address,fun _=>observer.snapshot.observed.observed site.physical⟩,
    record,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩,⟨_,record,rfl⟩⟩

/-- The logical output cut and actual successor thread entry order a prior
Observer before the adjacent stage's real write on the same physical byte.
No additional noMixed/taint guard or assumed Oracle is introduced. -/
theorem actual_history_observer_cause_to_next_write (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness) (read write : Nat)
    (observer writer : SequentialLocatedEvent)
    (readFound : trace.locate read=some observer) (writeFound : trace.locate write=some writer)
    (adjacent : observer.stage+1=writer.stage)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical))
    (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write site.physical value) :
    w.cause (.stream trace historyMemoryPlan) site.physical read write := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have writerSnapshot:=trace.locate_snapshot write writer writeFound
  have observerMember : observer.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨observer.stage,trace.locate_snapshot read observer readFound⟩
  have observerComplete:=trace.snapshot_complete observer.snapshot observerMember complete
  have startFound:=SequentialTrace.observed_start writer.snapshot.observed
  have startData:=List.getElem?_eq_some_iff.mp startFound
  let startCoord : Fin writer.snapshot.events.length:=⟨0,startData.1⟩
  let starting : SequentialLocatedEvent:=⟨writer.stage,writer.snapshot,startCoord⟩
  have startValue : starting.event=⟨.boundary writer.snapshot.launch,.boundary .kernelStart⟩ := startData.2
  have startingFound : trace.locate (trace.offset writer.stage)=some starting := by
    simpa only [starting,startCoord,Nat.add_zero] using
      trace.locate_at_stage writer.stage writer.snapshot writerSnapshot startCoord
  have sameDevice : observer.snapshot.launch.device=starting.snapshot.launch.device :=
    (actual_history_device cfg profile trace read observer readFound).trans
      (actual_history_device cfg profile trace write writer writeFound).symm
  have cut : trace.outputCutSW read (trace.offset writer.stage) := by
    refine ⟨observer,starting,site.address,readFound,startingFound,adjacent,observerComplete,sameDevice,?_,?_,?_,?_⟩
    · rw [kind];rfl
    · rw [kind];exact ⟨_,rfl⟩
    · exact congrArg Event.origin startValue
    · exact congrArg Event.kind startValue
  have after:=actual_history_start_before_write cfg profile valid trace w write writer writeFound site.physical value written
  obtain ⟨sourceAccess,sourceProxy⟩:=actual_history_observer_access cfg profile trace w read observer readFound site member kind
  obtain ⟨operation,record,access,writing,address,valueAt,layout⟩:=written
  change graph.memory? write=some operation at record
  have contains : access.footprint.contains address := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at valueAt
  have destinationAccess : graph.accessesAddress write address site.physical :=
    ⟨layout,operation,access,record,Or.inr writing,contains⟩
  have destinationProxy : graph.memoryProxy write .generic :=
    ⟨operation,record,actual_history_memory_proxy_generic cfg profile trace w.rf w.co w.sc write operation record⟩
  exact w.stream_output_cut_visibility trace historyMemoryPlan site.physical read (trace.offset writer.stage) write
    site.address address .generic .generic sourceAccess destinationAccess sourceProxy destinationProxy (by decide) cut (Or.inr after)

/-- The same actual output cut orders its Observer before writes in ANY
later stage. Only the control base is composed through intervening actual
launches;byte causality uses one original proxy/synchronization instance. -/
theorem actual_history_observer_cause_to_later_write (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness) (read write : Nat)
    (observer writer : SequentialLocatedEvent)
    (readFound : trace.locate read=some observer) (writeFound : trace.locate write=some writer)
    (later : observer.stage<writer.stage)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical))
    (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write site.physical value) :
    w.cause (.stream trace historyMemoryPlan) site.physical read write := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have plan:=(actual_sequential_plan cfg profile valid).control_plan
  have writerSnapshot:=trace.locate_snapshot write writer writeFound
  have writerBound:=(List.getElem?_eq_some_iff.mp writerSnapshot).1
  have observerMember : observer.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨observer.stage,trace.locate_snapshot read observer readFound⟩
  have nextBound : observer.stage+1<trace.snapshots.length := by omega
  let next:=trace.snapshots[observer.stage+1]
  have nextFound : trace.snapshots[observer.stage+1]?=some next := List.getElem?_eq_getElem nextBound
  have nextMember : next∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨observer.stage+1,nextFound⟩
  have cut:=trace.output_cut_at_adjacent_snapshot read observer readFound site kind next nextFound
    (trace.snapshot_complete observer.snapshot observerMember complete)
    (trace.snapshots_one_device plan observer.snapshot next observerMember nextMember)
  have startPath:=w.stream_scalar_start_before_start trace historyMemoryPlan plan
    (actual_snapshot_admitted cfg profile valid trace) (actual_history_graph_context cfg profile trace)
    complete (observer.stage+1) writer.stage (by omega) writerBound
  have writerPath:=actual_history_start_before_write cfg profile valid trace w write writer writeFound site.physical value written
  have after : w.base (.stream trace historyMemoryPlan) (trace.offset (observer.stage+1)) write := by
    rcases startPath with same | path
    · exact same.symm ▸ writerPath
    · exact w.stream_base_transitive trace historyMemoryPlan path writerPath
  obtain ⟨sourceAccess,sourceProxy⟩:=actual_history_observer_access cfg profile trace w read observer readFound site member kind
  obtain ⟨operation,record,access,writing,address,valueAt,layout⟩:=written
  change graph.memory? write=some operation at record
  have contains : access.footprint.contains address := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at valueAt
  have destinationAccess : graph.accessesAddress write address site.physical :=
    ⟨layout,operation,access,record,Or.inr writing,contains⟩
  have destinationProxy : graph.memoryProxy write .generic :=
    ⟨operation,record,actual_history_memory_proxy_generic cfg profile trace w.rf w.co w.sc write operation record⟩
  exact w.stream_output_cut_visibility trace historyMemoryPlan site.physical read (trace.offset (observer.stage+1)) write
    site.address address .generic .generic sourceAccess destinationAccess sourceProxy destinationProxy (by decide) cut (Or.inr after)

/-- Recover a real exit and completion edge after an actual writer. This
exports the control facts used by Observer reasoning without assuming memory
laws,an output value or independently consistent stage certificates. -/
theorem actual_history_write_before_end (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (write : Nat) (writer : SequentialLocatedEvent)
    (found : trace.locate write=some writer) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write byte value) :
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
  obtain ⟨operation,record,access,writing,_⟩:=written
  change graph.memory? write=some operation at record
  have actualRecord : writer.event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,eventFound,Option.bind_some] using record
  rcases actual_located_memory_regime cfg profile trace w.rf w.co w.sc write writer found operation actualRecord with
      ⟨_,_,thread,point,origin,owner,before,_⟩ | ⟨_,_,_,rfl⟩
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
  · cases writing

/-- Earlier actual writes are visible to a later stage's real Observer.
The actual exit/API/start/finish path composes only in base,and the final
same-byte synchronization/proxy rule remains the original one. -/
theorem actual_history_earlier_write_cause_to_observer (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness) (write read : Nat)
    (writer observer : SequentialLocatedEvent)
    (writeFound : trace.locate write=some writer) (readFound : trace.locate read=some observer)
    (earlier : writer.stage<observer.stage)
    (site : GlobalObservationSite) (member : site∈observer.snapshot.observed.domain.sites)
    (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical))
    (value : SymbolicByte)
    (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write site.physical value) :
    w.cause (.stream trace historyMemoryPlan) site.physical write read := by
  let graph:=w.graph (.stream trace historyMemoryPlan)
  have plan:=(actual_sequential_plan cfg profile valid).control_plan
  have writerSnapshot:=trace.locate_snapshot write writer writeFound
  have observerSnapshot:=trace.locate_snapshot read observer readFound
  have observerMember : observer.snapshot∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨observer.stage,observerSnapshot⟩
  have observerBound:=(List.getElem?_eq_some_iff.mp observerSnapshot).1
  have finishToStart:=w.stream_scalar_finish_before_later_start trace historyMemoryPlan plan
    (actual_snapshot_admitted cfg profile valid trace) (actual_history_graph_context cfg profile trace)
    complete writer.stage observer.stage writer.snapshot writerSnapshot earlier observerBound
  have startToEnd:=w.stream_scalar_start_before_finish trace historyMemoryPlan observer.stage observer.snapshot observerSnapshot
    (actual_snapshot_admitted cfg profile valid trace observer.snapshot observerMember)
    (actual_history_graph_context cfg profile trace observer.snapshot observerMember)
    (trace.snapshot_complete observer.snapshot observerMember complete)
  have endFound:=SequentialTrace.observed_finish observer.snapshot.observed
  have endData:=List.getElem?_eq_some_iff.mp endFound
  let endCoord : Fin observer.snapshot.events.length:=⟨1+observer.snapshot.observed.execution.events.length,endData.1⟩
  have endEvent : graph.event? (trace.offset observer.stage+endCoord.val)=some
      ⟨.boundary observer.snapshot.launch,.boundary .kernelEnd⟩ := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? (trace.offset observer.stage+endCoord.val)=_
    rw [historyMemoryPlan.graph_event_at_stage trace w.rf w.co w.sc observer.stage observer.snapshot observerSnapshot endCoord]
    exact congrArg some endData.2
  have observerEventFound : graph.event? read=some (observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical)) := by
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).event? read=_
    rw [historyMemoryPlan.graph_event,readFound];exact congrArg some kind
  have observed : graph.completionSW (trace.offset observer.stage+endCoord.val) read :=
    Or.inr (Or.inl ⟨_,_,observer.snapshot.launch,site.address,endEvent,observerEventFound,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have after:=w.stream_base_transitive trace historyMemoryPlan
    (w.stream_base_transitive trace historyMemoryPlan finishToStart startToEnd)
    (w.stream_completion_into_base trace historyMemoryPlan _ _ observed)
  obtain ⟨exit,before,completion⟩:=actual_history_write_before_end cfg profile trace complete w write writer writeFound site.physical value written
  obtain ⟨destinationAccess,destinationProxy⟩:=actual_history_observer_access cfg profile trace w read observer readFound site member kind
  obtain ⟨operation,record,access,writing,address,valueAt,layout⟩:=written
  change graph.memory? write=some operation at record
  have contains : access.footprint.contains address := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at valueAt
  have sourceAccess : graph.accessesAddress write address site.physical :=
    ⟨layout,operation,access,record,Or.inr writing,contains⟩
  have sourceProxy : graph.memoryProxy write .generic :=
    ⟨operation,record,actual_history_memory_proxy_generic cfg profile trace w.rf w.co w.sc write operation record⟩
  exact w.stream_completion_visibility trace historyMemoryPlan site.physical write exit
    (trace.offset writer.stage+(1+writer.snapshot.observed.execution.events.length)) read
    address site.address .generic .generic sourceAccess destinationAccess sourceProxy destinationProxy (by decide)
    (Or.inr before) completion (Or.inr after)

#print axioms actual_history_write_before_end
#print axioms actual_history_earlier_write_cause_to_observer
#print axioms actual_history_observer_cause_to_later_write
#print axioms actual_history_observer_access
#print axioms actual_history_observer_cause_to_next_write
#print axioms actual_history_start_before_write
#print axioms actual_history_write_cause_to_own_observer
end MoEPipeline
