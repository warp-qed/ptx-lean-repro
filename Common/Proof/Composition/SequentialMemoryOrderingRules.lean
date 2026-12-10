import Common.Proof.Execution.Memory.ScalarMemoryStartRules
import Common.Proof.Execution.Memory.ScalarMemoryGraphRules
import Common.Proof.Composition.SequentialMemoryGraphRules
import Common.Proof.Composition.ExecutionContextRules
import Common.Proof.Composition.SequentialTraceBoundaryRules

namespace PTX.Model
variable {stages : List SequentialStage} {initial final : InitialMemory}

/-- Completion belongs to each actual snapshot of a complete raw history. -/
theorem SequentialTrace.snapshot_complete (trace : SequentialTrace stages initial final)
    (snapshot : SequentialSnapshot) (member : snapshot∈trace.snapshots)
    (complete : trace.Complete) : snapshot.observed.execution.Complete := by
  induction trace generalizing snapshot with
  | nil memory=>simp [SequentialTrace.snapshots] at member
  | @cons stage rest incoming outgoing head nextIncoming tail ih=>
    change snapshot∈⟨stage.launch incoming,head⟩::tail.snapshots at member
    rcases List.mem_cons.mp member with same | inside
    · subst snapshot;exact complete.1
    · exact ih snapshot inside complete.2

/-- Event reindexing retains the literal real event,independently of memory
normalization,relation witnesses,Pre or Oracle. -/
theorem SequentialMemoryPlan.graph_event_at_stage (memory : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[stage]?=some snapshot) (localId : Fin snapshot.events.length) :
    (memory.graph trace rf co sc).event? (trace.offset stage+localId.val)=some snapshot.events[localId.val] := by
  rw [memory.graph_event,trace.locate_at_stage stage snapshot found localId]
  rfl

/-- The raw trace's actual adjacent snapshots generate the exact API edge,
without selecting memory sources or assuming per-launch Consistent. -/
theorem SequentialTrace.api_at_adjacent_snapshots (trace : SequentialTrace stages initial final)
    (stage : Nat) (first second : SequentialSnapshot)
    (firstFound : trace.snapshots[stage]?=some first)
    (secondFound : trace.snapshots[stage+1]?=some second)
    (complete : first.observed.execution.Complete)
    (device : first.launch.device=second.launch.device) :
    trace.apiSW (trace.offset stage+(1+first.observed.execution.events.length)) (trace.offset (stage+1)) := by
  have endFound:=SequentialTrace.observed_finish first.observed
  have endData:=List.getElem?_eq_some_iff.mp endFound
  let endCoord : Fin first.events.length:=⟨1+first.observed.execution.events.length,endData.1⟩
  let ending : SequentialLocatedEvent:=⟨stage,first,endCoord⟩
  have endingEvent : ending.event=⟨.boundary first.launch,.boundary .kernelEnd⟩ := endData.2
  have startFound:=SequentialTrace.observed_start second.observed
  have startData:=List.getElem?_eq_some_iff.mp startFound
  let startCoord : Fin second.events.length:=⟨0,startData.1⟩
  let starting : SequentialLocatedEvent:=⟨stage+1,second,startCoord⟩
  have startingEvent : starting.event=⟨.boundary second.launch,.boundary .kernelStart⟩ := startData.2
  have endLocated : trace.locate (trace.offset stage+(1+first.observed.execution.events.length))=some ending :=
    trace.locate_at_stage stage first firstFound endCoord
  have startLocated : trace.locate (trace.offset (stage+1))=some starting := by
    simpa only [starting,startCoord,Nat.add_zero] using
      trace.locate_at_stage (stage+1) second secondFound startCoord
  exact ⟨ending,starting,endLocated,startLocated,rfl,complete,device,
    congrArg Event.origin endingEvent,congrArg Event.kind endingEvent,
    congrArg Event.origin startingEvent,congrArg Event.kind startingEvent⟩

theorem SequentialTrace.snapshots_one_device (trace : SequentialTrace stages initial final)
    (plan : StreamControlPlan stages) (first second : SequentialSnapshot)
    (firstMember : first∈trace.snapshots) (secondMember : second∈trace.snapshots) :
    first.launch.device=second.launch.device := by
  obtain ⟨firstStage,firstIn,_,firstGeometry,_⟩:=trace.snapshot_stage_data first firstMember
  obtain ⟨secondStage,secondIn,_,secondGeometry,_⟩:=trace.snapshot_stage_data second secondMember
  change first.kernel.geometry.launch.device=second.kernel.geometry.launch.device
  rw [firstGeometry,secondGeometry]
  exact plan.2.2 firstStage firstIn secondStage secondIn

/-- An actual completed Observer site has its logical cut to the actual
adjacent stage start. Event numbering alone supplies no such edge. -/
theorem SequentialTrace.output_cut_at_adjacent_snapshot (trace : SequentialTrace stages initial final)
    (read : Nat) (observer : SequentialLocatedEvent) (found : trace.locate read=some observer)
    (site : GlobalObservationSite) (kind : observer.event=observerEvent observer.snapshot.launch site
      (observer.snapshot.observed.observed site.physical))
    (next : SequentialSnapshot) (nextFound : trace.snapshots[observer.stage+1]?=some next)
    (complete : observer.snapshot.observed.execution.Complete)
    (device : observer.snapshot.launch.device=next.launch.device) :
    trace.outputCutSW read (trace.offset (observer.stage+1)) := by
  have startFound:=SequentialTrace.observed_start next.observed
  have startData:=List.getElem?_eq_some_iff.mp startFound
  let startCoord : Fin next.events.length:=⟨0,startData.1⟩
  let starting : SequentialLocatedEvent:=⟨observer.stage+1,next,startCoord⟩
  have startValue : starting.event=⟨.boundary next.launch,.boundary .kernelStart⟩ := startData.2
  have startingFound : trace.locate (trace.offset (observer.stage+1))=some starting := by
    simpa only [starting,startCoord,Nat.add_zero] using
      trace.locate_at_stage (observer.stage+1) next nextFound startCoord
  refine ⟨observer,starting,site.address,found,startingFound,rfl,complete,device,?_,?_,?_,?_⟩
  · rw [kind];rfl
  · rw [kind];exact ⟨_,rfl⟩
  · exact congrArg Event.origin startValue
  · exact congrArg Event.kind startValue

namespace ConsistencyWitness

theorem stream_po_into_base (w : ConsistencyWitness)
    (trace : SequentialTrace stages initial final) (memory : SequentialMemoryPlan)
    (first last : Nat) (edge : (w.graph (.stream trace memory)).po first last) :
    w.base (.stream trace memory) first last :=
  w.original_base_into_stream_base trace memory first last
    ((w.graph (.stream trace memory)).po_into_wgmma_base w.barriers w.mbarriers edge)

theorem stream_completion_into_base (w : ConsistencyWitness)
    (trace : SequentialTrace stages initial final) (memory : SequentialMemoryPlan)
    (first last : Nat) (edge : (w.graph (.stream trace memory)).completionSW first last) :
    w.base (.stream trace memory) first last := by
  let graph:=w.graph (.stream trace memory)
  have ordinary:=graph.sw_into_ordinary_base w.barriers (Or.inr (Or.inr (Or.inr edge)))
  have copying:=graph.ordinary_base_subset_copy_aware_base w.barriers w.mbarriers ordinary
  exact w.original_base_into_stream_base trace memory first last
    (graph.copy_aware_base_subset_wgmma_base w.barriers w.mbarriers copying)

/-- The existing completion/proxy formula uses the computed stream base and
same-byte access endpoints. This does not take a closure of byte causality. -/
theorem stream_completion_visibility (w : ConsistencyWitness)
    (trace : SequentialTrace stages initial final) (memory : SequentialMemoryPlan)
    (byte : PhysicalByte) (first exit finish last : Nat)
    (ax ay : ByteAddress) (px py : Proxy)
    (hx : (w.graph (.stream trace memory)).accessesAddress first ax byte)
    (hy : (w.graph (.stream trace memory)).accessesAddress last ay byte)
    (hpx : (w.graph (.stream trace memory)).memoryProxy first px)
    (hpy : (w.graph (.stream trace memory)).memoryProxy last py)
    (notMap : py≠.tensormap)
    (before : Rel.optional (w.base (.stream trace memory)) first exit)
    (completed : (w.graph (.stream trace memory)).completionSW exit finish)
    (after : Rel.optional (w.base (.stream trace memory)) finish last) :
    w.cause (.stream trace memory) byte first last :=
  Or.inl (Or.inl (Or.inr ⟨ax,ay,px,py,exit,finish,hx,hy,hpx,hpy,notMap,
    before,Or.inl completed,after⟩))

/-- A complete admitted scalar-profile stage has a real start-to-finish
base path through one actual thread. This uses actual interpreter clocks and
exit records;empty output domains require no special-case assumption. -/
theorem stream_scalar_start_before_finish (w : ConsistencyWitness)
    (trace : SequentialTrace stages initial final) (memory : SequentialMemoryPlan)
    (stage : Nat) (snapshot : SequentialSnapshot) (found : trace.snapshots[stage]?=some snapshot)
    (admitted : KernelAdmitted snapshot.kernel)
    (context : ScalarMemoryRegime.GraphContext snapshot.kernel)
    (complete : snapshot.observed.execution.Complete) :
    w.base (.stream trace memory) (trace.offset stage)
      (trace.offset stage+(1+snapshot.observed.execution.events.length)) := by
  let graph:=w.graph (.stream trace memory)
  obtain ⟨gx,gy,gz,bx,blockY,bz,_⟩:=admitted.geometry
  let thread : ThreadCoord snapshot.kernel.geometry:=
    ⟨⟨⟨0,gx⟩,⟨0,gy⟩,⟨0,gz⟩⟩,⟨⟨0,bx⟩,⟨0,blockY⟩,⟨0,bz⟩⟩⟩
  have started:=MachineState.run_initial_thread_start snapshot.kernel thread
    (snapshot.observed.execution.oracle thread) (snapshot.observed.execution.steps thread) admitted.instructions
  have rawMember : (⟨.program ⟨snapshot.kernel.geometry.threadId thread,0,0,0⟩,.threadStart⟩ : Event SymbolicByte)∈
      snapshot.observed.execution.threadEvents thread := started
  have member:=ScalarMemoryRegime.raw_event_in_observed snapshot.kernel context snapshot.observed _
    ((snapshot.observed.execution.event_mem _).mpr ⟨thread,rawMember⟩)
  obtain ⟨startLocal,startFound⟩:=List.mem_iff_getElem?.mp member
  have startData:=List.getElem?_eq_some_iff.mp startFound
  let threadStartCoord : Fin snapshot.events.length:=⟨startLocal,startData.1⟩
  let threadStart:=trace.offset stage+startLocal
  have threadStartEvent : graph.event? threadStart=some
      ⟨.program ⟨snapshot.kernel.geometry.threadId thread,0,0,0⟩,.threadStart⟩ := by
    change (memory.graph trace w.rf w.co w.sc).event? (trace.offset stage+threadStartCoord.val)=_
    rw [memory.graph_event_at_stage trace w.rf w.co w.sc stage snapshot found threadStartCoord]
    exact congrArg some startData.2
  obtain ⟨exitLocal,exitFound⟩:=ScalarMemoryRegime.complete_exit_event snapshot.kernel context snapshot.observed
    complete w.rf w.co w.sc thread
  have exitData:=List.getElem?_eq_some_iff.mp exitFound
  let exitCoord : Fin snapshot.events.length:=⟨exitLocal,exitData.1⟩
  let exit:=trace.offset stage+exitLocal
  have exitEvent : graph.event? exit=some
      ⟨.program ⟨snapshot.kernel.geometry.threadId thread,
        ScalarMemoryRegime.retiredClock (snapshot.observed.execution.finalState thread),0,0⟩,.threadExit⟩ := by
    change (memory.graph trace w.rf w.co w.sc).event? (trace.offset stage+exitCoord.val)=_
    rw [memory.graph_event_at_stage trace w.rf w.co w.sc stage snapshot found exitCoord]
    exact congrArg some exitData.2
  have positive:=ScalarMemoryRegime.run_retired_clock_positive snapshot.kernel thread
    (snapshot.observed.execution.oracle thread) (snapshot.observed.execution.steps thread)
    admitted.instructions context.accepted (complete thread)
  have po : graph.po threadStart exit := by
    refine ⟨⟨snapshot.kernel.geometry.threadId thread,0,0,0⟩,
      ⟨snapshot.kernel.geometry.threadId thread,ScalarMemoryRegime.retiredClock (snapshot.observed.execution.finalState thread),0,0⟩,
      ?_,?_,rfl,Or.inl positive⟩
    · simp [ExecutionGraph.programPoint,threadStartEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,exitEvent,Event.programPoint,EventOrigin.programPoint]
  have entryFound:=SequentialTrace.observed_start snapshot.observed
  have entryData:=List.getElem?_eq_some_iff.mp entryFound
  let entryCoord : Fin snapshot.events.length:=⟨0,entryData.1⟩
  have entryValue : snapshot.events[0]'entryCoord.isLt=⟨.boundary snapshot.launch,.boundary .kernelStart⟩ := entryData.2
  have entryEvent : graph.event? (trace.offset stage)=some ⟨.boundary snapshot.launch,.boundary .kernelStart⟩ := by
    change (memory.graph trace w.rf w.co w.sc).event? (trace.offset stage)=_
    simpa only [entryCoord,Nat.add_zero,entryValue] using
      memory.graph_event_at_stage trace w.rf w.co w.sc stage snapshot found entryCoord
  have endFound:=SequentialTrace.observed_finish snapshot.observed
  have endData:=List.getElem?_eq_some_iff.mp endFound
  let endCoord : Fin snapshot.events.length:=⟨1+snapshot.observed.execution.events.length,endData.1⟩
  have endEvent : graph.event? (trace.offset stage+endCoord.val)=some
      ⟨.boundary snapshot.launch,.boundary .kernelEnd⟩ := by
    change (memory.graph trace w.rf w.co w.sc).event? (trace.offset stage+endCoord.val)=_
    rw [memory.graph_event_at_stage trace w.rf w.co w.sc stage snapshot found endCoord]
    exact congrArg some endData.2
  have launched : graph.completionSW (trace.offset stage) threadStart :=
    Or.inr (Or.inr (Or.inl ⟨_,_,_,snapshot.launch,entryEvent,threadStartEvent,rfl,rfl,rfl,rfl,
      LaunchGeometry.threadId_launch snapshot.kernel.geometry thread⟩))
  have done : graph.completionSW exit (trace.offset stage+endCoord.val) :=
    Or.inl ⟨_,_,_,snapshot.launch,exitEvent,endEvent,rfl,rfl,rfl,rfl,
      LaunchGeometry.threadId_launch snapshot.kernel.geometry thread⟩
  exact w.stream_base_transitive trace memory
    (w.stream_base_transitive trace memory
      (w.stream_completion_into_base trace memory _ _ launched) (w.stream_po_into_base trace memory _ _ po))
    (w.stream_completion_into_base trace memory _ _ done)

/-- Actual finite scalar stages supply all intervening control paths. The
closure is the existing stream BASE;byte causality is left unchanged. -/
theorem stream_scalar_start_before_start (w : ConsistencyWitness)
    (trace : SequentialTrace stages initial final) (memory : SequentialMemoryPlan)
    (plan : StreamControlPlan stages)
    (admitted : ∀ snapshot∈trace.snapshots,KernelAdmitted snapshot.kernel)
    (profiles : (snapshot : SequentialSnapshot) → snapshot∈trace.snapshots →
      ScalarMemoryRegime.GraphContext snapshot.kernel)
    (complete : trace.Complete) (first last : Nat)
    (ordered : first≤last) (bounded : last<trace.snapshots.length) :
    Rel.optional (w.base (.stream trace memory)) (trace.offset first) (trace.offset last) := by
  revert ordered bounded
  induction last with
  | zero=>
    intro ordered bounded
    have same : first=0 := by omega
    subst first
    exact Or.inl rfl
  | succ last previous=>
    intro ordered bounded
    by_cases same : first=last+1
    · rw [same];exact Or.inl rfl
    have earlier : first≤last := by omega
    have lastBound : last<trace.snapshots.length := by omega
    have prior:=previous earlier lastBound
    let before:=trace.snapshots[last]
    let after:=trace.snapshots[last+1]
    have beforeFound : trace.snapshots[last]?=some before := List.getElem?_eq_getElem lastBound
    have afterFound : trace.snapshots[last+1]?=some after := List.getElem?_eq_getElem bounded
    have beforeMember : before∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨last,beforeFound⟩
    have afterMember : after∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨last+1,afterFound⟩
    have done:=trace.snapshot_complete before beforeMember complete
    have stagePath:=w.stream_scalar_start_before_finish trace memory last before beforeFound
      (admitted before beforeMember) (profiles before beforeMember) done
    have api:=trace.api_at_adjacent_snapshots last before after beforeFound afterFound done
      (trace.snapshots_one_device plan before after beforeMember afterMember)
    have nextPath:=w.stream_base_transitive trace memory stagePath
      (w.actual_api_into_stream_base trace memory _ _ api)
    rcases prior with equal | path
    · exact Or.inr (equal.symm ▸ nextPath)
    · exact Or.inr (w.stream_base_transitive trace memory path nextPath)

/-- A completed earlier stage ends before any later actual stage starts,
including nonadjacent stages and stages with no allocated output elements. -/
theorem stream_scalar_finish_before_later_start (w : ConsistencyWitness)
    (trace : SequentialTrace stages initial final) (memory : SequentialMemoryPlan)
    (plan : StreamControlPlan stages)
    (admitted : ∀ snapshot∈trace.snapshots,KernelAdmitted snapshot.kernel)
    (profiles : (snapshot : SequentialSnapshot) → snapshot∈trace.snapshots →
      ScalarMemoryRegime.GraphContext snapshot.kernel)
    (complete : trace.Complete) (first last : Nat) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[first]?=some snapshot)
    (ordered : first<last) (bounded : last<trace.snapshots.length) :
    w.base (.stream trace memory)
      (trace.offset first+(1+snapshot.observed.execution.events.length)) (trace.offset last) := by
  have nextBound : first+1<trace.snapshots.length := by omega
  let next:=trace.snapshots[first+1]
  have nextFound : trace.snapshots[first+1]?=some next := List.getElem?_eq_getElem nextBound
  have member : snapshot∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨first,found⟩
  have nextMember : next∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨first+1,nextFound⟩
  have api:=trace.api_at_adjacent_snapshots first snapshot next found nextFound
    (trace.snapshot_complete snapshot member complete)
    (trace.snapshots_one_device plan snapshot next member nextMember)
  have apiPath:=w.actual_api_into_stream_base trace memory _ _ api
  have suffix:=w.stream_scalar_start_before_start trace memory plan admitted profiles complete
    (first+1) last (by omega) bounded
  rcases suffix with same | path
  · exact same ▸ apiPath
  · exact w.stream_base_transitive trace memory apiPath path

end ConsistencyWitness
universe uHistoryRead
/-- A readonly event cannot race a writer that is ordered on its actual read
byte in either direction. No global SC or cause transitivity is assumed. -/
theorem ByteGraph.readonly_no_race_of_comparable_writes {Byte : Type uHistoryRead}
    (graph : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat) (read : Nat)
    (readonly : ∀ byte value,¬graph.writes read byte value)
    (comparable : ∀ byte value,graph.reads read byte value →
      ∀ write written,graph.writes write byte written → cause byte write read ∨ cause byte read write) :
    ∀ other,¬graph.dataRace po cause read other ∧ ¬graph.dataRace po cause other read := by
  intro other
  constructor
  · rintro ⟨byte,conflict,forward,backward,_⟩
    rcases conflict.2.2 with ⟨⟨written,write⟩,_⟩ | ⟨⟨value,reading⟩,⟨written,write⟩⟩
    · exact readonly byte written write
    · rcases comparable byte value reading other written write with earlier | later
      · exact backward earlier
      · exact forward later
  · rintro ⟨byte,conflict,forward,backward,_⟩
    rcases conflict.2.2 with ⟨⟨written,write⟩,(⟨value,reading⟩ | ⟨value,reading⟩)⟩ | ⟨_,⟨written,write⟩⟩
    · rcases comparable byte value reading other written write with earlier | later
      · exact forward earlier
      · exact backward later
    · exact readonly byte value reading
    · exact readonly byte written write

#print axioms ByteGraph.readonly_no_race_of_comparable_writes
#print axioms SequentialTrace.output_cut_at_adjacent_snapshot
#print axioms ConsistencyWitness.stream_scalar_start_before_start
#print axioms ConsistencyWitness.stream_scalar_finish_before_later_start
#print axioms SequentialTrace.api_at_adjacent_snapshots
#print axioms SequentialTrace.snapshots_one_device
#print axioms ConsistencyWitness.stream_scalar_start_before_finish
#print axioms SequentialTrace.snapshot_complete
#print axioms SequentialMemoryPlan.graph_event_at_stage
#print axioms ConsistencyWitness.stream_po_into_base
#print axioms ConsistencyWitness.stream_completion_into_base
#print axioms ConsistencyWitness.stream_completion_visibility
end PTX.Model
