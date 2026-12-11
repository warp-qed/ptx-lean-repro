import Common.Proof
import Tests.Execution.CpAsyncWeak
import Common.Proof.Relations.CopyWaitCausalityRules

namespace PTX.Tests.CpAsyncSynchronizedExecution
open PTX.Model
open PTX.Tests.CpAsyncWeakExecution

def freshValue : BitVec 64 := 0
def freshBytes : Fin 8 → SymbolicByte := integerBytes 8 freshValue
def loadAccess : MemoryAccess SymbolicByte := ⟨copyAccess.footprint,freshBytes⟩
def storeAccess : MemoryAccess SymbolicByte := ⟨⟨.global 0,0,8,by decide,by decide⟩,freshBytes⟩
def oracle : Oracle := fun q => if q=0 then .bytes 8 inputBytes else .scalar (.bits 64 freshValue)
def afterCommit : MachineState :=
  (afterCopy.emitKinds geometry coord [.asyncCommit .copy]).advance
def afterWait : MachineState :=
  (afterCommit.emitKinds geometry coord [.asyncWait ⟨.copy,0,.full⟩]).advance
def loadEvent : Event SymbolicByte :=
  ⟨.program ⟨thread,4,0,0⟩,.memory
    ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩⟩
def storeEvent : Event SymbolicByte :=
  ⟨.program ⟨thread,5,0,0⟩,.memory
    ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some storeAccess⟩⟩
def afterLoad : MachineState :=
  ({afterWait with query := 2,events := afterWait.events++[loadEvent]}.advance).write 0 (.bits 64 freshValue)
def afterStore : MachineState :=
  {afterLoad with events := afterLoad.events++[storeEvent]}.advance
def afterExit : MachineState :=
  { afterStore.advance with
    status := .exited
    events := afterStore.events++[⟨.program ⟨thread,6,0,0⟩,.threadExit⟩] }
def program : List Instruction :=
  [⟨none,.cpAsync copySpec⟩,⟨none,.asyncCommit .copy⟩,
    ⟨none,.asyncWait ⟨.copy,0,.full⟩⟩,⟨none,.load loadSpec⟩,
    ⟨none,.store storeSpec⟩,⟨none,.scalar .exit⟩]

theorem load_access_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0 ⟨8,by decide,freshBytes⟩ 8=.ok loadAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)
theorem store_access_valid :
    MachineState.makeMemoryAccess memory thread .global 0 ⟨8,by decide,freshBytes⟩ 8=.ok storeAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 0 _ 8 ⟨.global 0,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem actual_copy : state.evalCpAsync geometry coord memory oracle copySpec=.ok afterCopy := by
  have hp : paddedBytes inputBytes 8=inputBytes := by funext i;simp [paddedBytes]
  apply MachineState.evalCpAsync_nonempty (ordinary := by rfl) state geometry coord memory oracle copySpec 16 0 8 (by decide)
    ⟨8,by decide,inputBytes⟩ sourceAccess copyAccess
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · rfl
  · exact source_access_valid
  · change MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨8,by decide,paddedBytes inputBytes 8⟩ 8=.ok copyAccess
    rw [hp]
    exact copy_access_valid

theorem actual_load : afterWait.evalLoad geometry coord memory oracle loadSpec=.ok afterLoad := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 freshValue)=some ⟨8,by decide,freshBytes⟩ := rfl
  have ha := load_access_valid
  dsimp [thread] at ha
  simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.readOracle,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
    he,IntegerWidth.bits,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,afterWait,afterCommit,afterCopy,state,MachineState.initial,
    MachineState.advance,MachineState.emitKinds,oracle,loadAccess,ha,afterLoad,loadEvent,
    MachineState.emitMemory,MachineState.write,Except.mapError,pure,bind,Except.bind,Except.pure]
  rfl
theorem actual_store : afterLoad.evalStore geometry coord memory storeSpec=.ok afterStore := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 freshValue)=some ⟨8,by decide,freshBytes⟩ := rfl
  have ha := store_access_valid
  dsimp [thread] at ha
  simp [MachineState.evalStore,storeSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.requireTransferType,ScalarType.acceptsRegister,ScalarType.accepts,he,IntegerWidth.bits,
    ordinaryMemorySemanticsIn,ordinaryStoreWritable,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    afterLoad,afterWait,afterCommit,afterCopy,state,MachineState.initial,MachineState.advance,MachineState.emitKinds,
    MachineState.write,put,storeAccess,ha,afterStore,storeEvent,MachineState.emitMemory,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem run_copy (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 1=afterCopy := by
  change state.step geometry coord profile memory oracle ⟨none,.cpAsync copySpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_copy];rfl
theorem run_commit (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 2=afterCommit := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 1)=_
  rw [run_copy];rfl
theorem run_wait (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 3=afterWait := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 2)=_
  rw [run_commit];rfl
theorem run_load (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 4=afterLoad := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 3)=_
  rw [run_wait]
  change afterWait.step geometry coord profile memory oracle ⟨none,.load loadSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_load];rfl
theorem run_store (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 5=afterStore := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 4)=_
  rw [run_load]
  change afterLoad.step geometry coord profile memory oracle ⟨none,.store storeSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_store];rfl
theorem run_exit (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 6=afterExit := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 5)=_
  rw [run_store];rfl

def kernel (profile : MachineProfile) : KernelLaunch := ⟨program,geometry,profile,memory,initialBytes⟩
def execution (profile : MachineProfile) : ExecutionCandidate (kernel profile) :=
  ⟨fun _ => oracle,fun _ => 6⟩
def observedValues (byte : PhysicalByte) : SymbolicByte :=
  if h : byte.offset < 8 then
    if byte.allocation=2 then freshBytes ⟨byte.offset,h⟩ else initialBytes byte
  else initialBytes byte
def observedExecution (profile : MachineProfile) : ObservedExecution (kernel profile) :=
  ⟨execution profile,observationDomain,observedValues⟩
def prefixEvents : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++afterExit.events++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]

theorem actual_complete (profile : MachineProfile) : (execution profile).Complete := by
  intro t
  have ht := only_thread t
  subst t
  change (MachineState.run program geometry coord profile memory oracle 6).status=.exited
  rw [run_exit]
  rfl
theorem execution_events (profile : MachineProfile) : (execution profile).events=afterExit.events := by
  have ht : geometry.threadCoords=[coord] := rfl
  change geometry.threadCoords.flatMap (fun t : ThreadCoord geometry => (execution profile).threadEvents t)=_
  rw [ht]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (MachineState.run program geometry coord profile memory oracle 6).events=_
  rw [run_exit]
theorem observed_events (profile : MachineProfile) :
    (observedExecution profile).events=prefixEvents++
      observationSites.map (fun site => observerEvent geometry.launch site (observedValues site.physical)) := by
  simp only [ObservedExecution.events,ObservedExecution.observerEvents,observedExecution]
  rw [execution_events]
  rfl

noncomputable def shapeGraph (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  (observedExecution profile).toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)
def selectedSource (byte : PhysicalByte) : WriteSource :=
  if byte.allocation=2 then .event 8 else if byte.allocation=1 then .event 4 else .initial
noncomputable def readsFrom (profile : MachineProfile) (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop :=
  source=selectedSource byte ∧
    (shapeGraph profile).toByteGraph.readsByte read byte
noncomputable def coherence (profile : MachineProfile) (byte : PhysicalByte) (source target : WriteSource) : Prop :=
  source=.initial ∧ ∃ write written,target=.event write ∧ (shapeGraph profile).toByteGraph.writes write byte written
noncomputable def graph (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  (observedExecution profile).toGraph (readsFrom profile) (coherence profile) (fun _ _ => False)

theorem prefix_inventory : prefixEvents=[
    ⟨.boundary geometry.launch,.boundary .kernelStart⟩,
    ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
    ⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .copy⟩⟩,
    ⟨.asynchronous thread 1 0 0,
      .memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some sourceAccess,none⟩⟩,
    ⟨.asynchronous thread 1 0 1,
      .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩⟩,
    ⟨.program ⟨thread,2,0,0⟩,.asyncCommit .copy⟩,
    ⟨.program ⟨thread,3,0,0⟩,.asyncWait ⟨.copy,0,.full⟩⟩,
    loadEvent,storeEvent,⟨.program ⟨thread,6,0,0⟩,.threadExit⟩,
    ⟨.boundary geometry.launch,.boundary .kernelEnd⟩] := rfl
theorem prefix_length : prefixEvents.length=11 := rfl
theorem prefix_event (profile : MachineProfile) (id : Nat) (hi : id < 11) :
    (graph profile).event? id=prefixEvents[id]? := by
  change (observedExecution profile).events[id]?=_
  rw [observed_events]
  exact List.getElem?_append_left hi

#print axioms actual_complete
#print axioms observed_events
theorem event_partition (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) :
    (id < 11 ∧ prefixEvents[id]?=some event) ∨
      (11 ≤ id ∧ ∃ site ∈ observationSites,
        event=observerEvent geometry.launch site (observedValues site.physical)) := by
  by_cases hi : id < 11
  · exact Or.inl ⟨hi,by rwa [prefix_event profile id hi] at he⟩
  · change (observedExecution profile).events[id]?=some event at he
    rw [observed_events,List.getElem?_append_right (by exact Nat.le_of_not_gt hi)] at he
    obtain ⟨site,hs,hsite⟩ := List.mem_map.mp (List.mem_of_getElem? he)
    exact Or.inr ⟨by omega,site,hs,hsite.symm⟩

theorem actual_memory_operations (profile : MachineProfile) (id : Nat)
    (operation : MemoryOperation SymbolicByte) (hm : (graph profile).memory? id=some operation) :
    (id=3 ∧ operation=⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some sourceAccess,none⟩) ∨
    (id=4 ∧ operation=⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩) ∨
    (id=7 ∧ operation=⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩) ∨
    (id=8 ∧ operation=⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some storeAccess⟩) ∨
    (∃ site ∈ observationSites,
      (graph profile).event? id=some (observerEvent geometry.launch site (observedValues site.physical)) ∧
      operation=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => observedValues site.physical⟩,none⟩) := by
  obtain ⟨event,he,hop⟩ : ∃ event,(graph profile).event? id=some event ∧ event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases event_partition profile id event he with ⟨hi,hprefix⟩ | ⟨_,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hprefix
    all_goals cases hprefix
    all_goals simp only [Event.memory?,loadEvent,storeEvent] at hop
    all_goals cases hop
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  · cases hop
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨site,hs,he,rfl⟩)))

theorem actual_write_cases (profile : MachineProfile) (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (graph profile).toByteGraph.writes id byte written) :
    (id=4 ∧ copyAccess.atPhysical memory.layout byte written) ∨
    (id=8 ∧ storeAccess.atPhysical memory.layout byte written) := by
  obtain ⟨operation,hm,access,hwrite,hphysical⟩ := hw
  change (graph profile).memory? id=some operation at hm
  rcases actual_memory_operations profile id operation hm with ⟨_,rfl⟩ | ⟨hid,rfl⟩ |
      ⟨_,rfl⟩ | ⟨hid,rfl⟩ | ⟨site,hs,he,rfl⟩
  · cases hwrite
  · cases hwrite
    exact Or.inl ⟨hid,hphysical⟩
  · cases hwrite
  · cases hwrite
    exact Or.inr ⟨hid,hphysical⟩
  · cases hwrite

theorem actual_read_cases (profile : MachineProfile) (id : Nat) (byte : PhysicalByte) (readValue : SymbolicByte)
    (hr : (graph profile).toByteGraph.reads id byte readValue) :
    (id=3 ∧ sourceAccess.atPhysical memory.layout byte readValue) ∨
    (id=7 ∧ loadAccess.atPhysical memory.layout byte readValue) ∨
    (∃ site ∈ observationSites,
      (graph profile).event? id=some (observerEvent geometry.launch site (observedValues site.physical)) ∧
      (MemoryAccess.mk (singletonFootprint site.address) (fun _ => observedValues site.physical)).atPhysical
        memory.layout byte readValue) := by
  obtain ⟨operation,hm,access,hread,hphysical⟩ := hr
  change (graph profile).memory? id=some operation at hm
  rcases actual_memory_operations profile id operation hm with ⟨hid,rfl⟩ | ⟨_,rfl⟩ |
      ⟨hid,rfl⟩ | ⟨_,rfl⟩ | ⟨site,hs,he,rfl⟩
  · cases hread
    exact Or.inl ⟨hid,hphysical⟩
  · cases hread
  · cases hread
    exact Or.inr (Or.inl ⟨hid,hphysical⟩)
  · cases hread
  · cases hread
    exact Or.inr (Or.inr ⟨site,hs,he,hphysical⟩)

#print axioms actual_memory_operations
#print axioms actual_write_cases
#print axioms actual_read_cases




theorem load_physical_index (byte : PhysicalByte) (value : SymbolicByte)
    (h : loadAccess.atPhysical memory.layout byte value) :
    ∃ i : Fin 8,byte=⟨1,i.val⟩ ∧ value=freshBytes i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  change memory.layout (copyAccess.footprint.byteAt i)=some byte at hl
  rw [shared_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩

theorem store_physical_index (byte : PhysicalByte) (value : SymbolicByte)
    (h : storeAccess.atPhysical memory.layout byte value) :
    ∃ i : Fin 8,byte=⟨2,i.val⟩ ∧ value=freshBytes i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  change memory.layout (CpAsyncWeakExecution.storeAccess.footprint.byteAt i)=some byte at hl
  rw [output_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩


theorem actual_write_location (profile : MachineProfile) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (graph profile).toByteGraph.writes id byte value) :
    (id=4 ∧ ∃ i : Fin 8,byte=⟨1,i.val⟩ ∧ value=inputBytes i) ∨
    (id=8 ∧ ∃ i : Fin 8,byte=⟨2,i.val⟩ ∧ value=freshBytes i) := by
  rcases actual_write_cases profile id byte value h with ⟨hid,hp⟩ | ⟨hid,hp⟩
  · exact Or.inl ⟨hid,copy_physical_index byte value hp⟩
  · exact Or.inr ⟨hid,store_physical_index byte value hp⟩

theorem writes_unique_per_byte (profile : MachineProfile) (x y : Nat) (byte : PhysicalByte) (a b : SymbolicByte)
    (hx : (graph profile).toByteGraph.writes x byte a)
    (hy : (graph profile).toByteGraph.writes y byte b) : x=y := by
  rcases actual_write_location profile x byte a hx with ⟨rfl,i,hi,_⟩ | ⟨rfl,i,hi,_⟩
  all_goals
    rcases actual_write_location profile y byte b hy with ⟨rfl,j,hj,_⟩ | ⟨rfl,j,hj,_⟩
    all_goals first | rfl | (have h:=congrArg PhysicalByte.allocation (hi.symm.trans hj); cases h)

#print axioms writes_unique_per_byte



theorem actual_store_byte (profile : MachineProfile) (i : Fin 8) :
    (graph profile).toByteGraph.writes 8 ⟨2,i.val⟩ (freshBytes i) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some storeAccess⟩,?_,
    storeAccess,rfl,storeAccess.footprint.byteAt i,MemoryAccess.atAddress_byteAt storeAccess i,output_byte_resolves i⟩
  change ((graph profile).event? 8).bind Event.memory?=_
  rw [prefix_event profile 8 (by decide)]
  rfl

theorem actual_copy_byte (profile : MachineProfile) (i : Fin 8) :
    (graph profile).toByteGraph.writes 4 ⟨1,i.val⟩ (inputBytes i) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩,?_,
    copyAccess,rfl,copyAccess.footprint.byteAt i,MemoryAccess.atAddress_byteAt copyAccess i,shared_byte_resolves i⟩
  change ((graph profile).event? 4).bind Event.memory?=_
  rw [prefix_event profile 4 (by decide)]
  rfl

theorem actual_load_byte (profile : MachineProfile) (i : Fin 8) :
    (graph profile).toByteGraph.reads 7 ⟨1,i.val⟩ (freshBytes i) := by
  refine ⟨⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩,?_,
    loadAccess,rfl,loadAccess.footprint.byteAt i,MemoryAccess.atAddress_byteAt loadAccess i,shared_byte_resolves i⟩
  change ((graph profile).event? 7).bind Event.memory?=_
  rw [prefix_event profile 7 (by decide)]
  rfl


theorem observer_physical_value (site : GlobalObservationSite) (hs : site ∈ observationSites)
    (byte : PhysicalByte) (value : SymbolicByte)
    (h : (MemoryAccess.mk (singletonFootprint site.address) (fun _ => observedValues site.physical)).atPhysical
      memory.layout byte value) :
    byte=site.physical ∧ value=observedValues site.physical :=
  observer_access_physical_unique memory.layout site (observedValues site.physical) byte value
    (observationDomain.resolved site hs) h

theorem chosen_source_value (profile : MachineProfile) (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (hr : (graph profile).toByteGraph.reads read byte value) :
    (graph profile).toByteGraph.sourceValue byte
      (selectedSource byte) value := by
  rcases actual_read_cases profile read byte value hr with ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨site,hs,he,hp⟩
  · obtain ⟨i,rfl,rfl⟩ := source_physical_index byte value hp
    change initialBytes ⟨0,i.val⟩=inputBytes i
    simp [initialBytes,i.isLt]
  · obtain ⟨i,rfl,rfl⟩ := load_physical_index byte value hp
    change (graph profile).toByteGraph.writes 4 ⟨1,i.val⟩ (freshBytes i)
    exact actual_copy_byte profile i
  · obtain ⟨rfl,rfl⟩ := observer_physical_value site hs byte value hp
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      change (graph profile).toByteGraph.writes 8 ⟨2,i.val⟩ (observedValues ⟨2,i.val⟩)
      simpa [observedValues,i.isLt] using actual_store_byte profile i
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      change initialBytes ⟨0,i.val⟩=observedValues ⟨0,i.val⟩
      simp [observedValues,i.isLt]

theorem reads_from_endpoints (profile : MachineProfile) : (graph profile).rfEndpoints := by
  intro byte source read hrf
  obtain ⟨rfl,value,hr⟩ := hrf
  exact ⟨⟨value,hr⟩,value,chosen_source_value profile read byte value hr⟩

theorem coherence_endpoints (profile : MachineProfile) : (graph profile).coEndpoints := by
  rintro byte source target ⟨rfl,write,written,rfl,hw⟩
  exact ⟨⟨initialBytes byte,rfl⟩,written,hw⟩

theorem read_source_law (profile : MachineProfile) (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph profile).toByteGraph.ReadSourceLaw po cause := by
  intro read byte ⟨value,hr⟩ _
  refine ⟨(selectedSource byte),
    ⟨value,chosen_source_value profile read byte value hr⟩,⟨rfl,value,hr⟩,?_⟩
  intro source hs
  exact hs.1

theorem value_agreement (profile : MachineProfile) (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph profile).toByteGraph.ValueAgreement po cause := by
  rintro read byte source value hr _ ⟨rfl,_⟩
  exact chosen_source_value profile read byte value hr

theorem coherence_structure (profile : MachineProfile) :
    (graph profile).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,coherence_endpoints profile,?_⟩
  · rintro byte source ⟨rfl,write,written,h,_⟩
    cases h
  · rintro byte x y z ⟨rfl,write,written,rfl,_⟩ ⟨h,_⟩
    cases h
  · intro byte write written hw
    exact ⟨rfl,write,written,rfl,hw⟩

#print axioms value_agreement
#print axioms coherence_structure




def fixtureKind : EventKind SymbolicByte → Prop
  | .threadStart | .threadExit | .boundary _ | .asyncIssue _ | .asyncCommit _ | .asyncWait _ | .memory _ => True
  | _ => False

theorem kind_inventory (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) : fixtureKind event.kind := by
  rcases event_partition profile id event he with ⟨hi,hp⟩ | ⟨_,site,_,rfl⟩
  · have hm := List.mem_of_getElem? hp
    rw [prefix_inventory] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals trivial
  · trivial



def ordinalShape (id : Nat) (event : Event SymbolicByte) : Prop :=
  match event.origin with
  | .observer _ _ => 11 ≤ id
  | .asynchronous _ _ _ _ => 3 ≤ id ∧ id ≤ 4
  | .program _ => match event.kind with
    | .threadStart => id=1
    | .threadExit => id=9
    | _ => True
  | .boundary _ => match event.kind with
    | .boundary .kernelStart => id=0
    | .boundary .kernelEnd => id=10
    | _ => False

theorem event_ordinals (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) : ordinalShape id event := by
  rcases event_partition profile id event he with ⟨hi,hp⟩ | ⟨hi,site,_,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hp
    all_goals cases hp
    all_goals norm_num [ordinalShape,loadEvent,storeEvent]
  · exact hi

def programEventIndex (instruction : Nat) : Nat :=
  if instruction ≤ 1 then instruction+1 else instruction+3

theorem program_ordinals (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (hp : (graph profile).programPoint id=some point) :
    point.phase=0 ∧ id=programEventIndex point.instruction := by
  obtain ⟨event,he,hp⟩ : ∃ event,(graph profile).event? id=some event ∧ event.programPoint=some point := by
    simpa only [ExecutionGraph.programPoint,Option.bind_eq_some_iff] using hp
  rcases event_partition profile id event he with ⟨hi,hraw⟩ | ⟨_,site,_,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals cases hraw
    all_goals simp only [loadEvent,storeEvent,Event.programPoint,EventOrigin.programPoint] at hp
    all_goals cases hp
    all_goals simp [programEventIndex]
  · cases hp

theorem po_forward (profile : MachineProfile) (x y : Nat) (h : (graph profile).po x y) : x < y := by
  obtain ⟨p,q,hp,hq,hbefore⟩ := h
  obtain ⟨hpp,rfl⟩ := program_ordinals profile x p hp
  obtain ⟨hqp,rfl⟩ := program_ordinals profile y q hq
  have hi : p.instruction < q.instruction := by have hb:=hbefore.2;omega
  unfold programEventIndex
  split <;> split <;> omega

theorem actual_async_wait (profile : MachineProfile) (id : Nat)
    (point : ProgramPoint) (wait : AsyncWait)
    (h : (graph profile).asyncWait? id=some (point,wait)) :
    id=6 ∧ point=⟨thread,3,0,0⟩ ∧ wait=⟨.copy,0,.full⟩ := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.asyncWait?,he] at h
  | some event =>
    rcases event_partition profile id event he with ⟨hi,hp⟩ | ⟨_,site,_,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hp
      all_goals cases hp
      all_goals simp [ExecutionGraph.asyncWait?,he,loadEvent,storeEvent] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,rfl,rfl⟩
    · simp [ExecutionGraph.asyncWait?,he,observerEvent] at h

theorem only_copy_wait (profile : MachineProfile) (id : Nat)
    (point : ProgramPoint) (wait : AsyncWait)
    (h : (graph profile).asyncWait? id=some (point,wait)) : wait.family=.copy := by
  rw [(actual_async_wait profile id point wait h).2.2]

theorem no_strong_write (profile : MachineProfile) (id : Nat) : ¬(graph profile).strongWrite id := by
  rintro ⟨event,he,operation,access,scope,hm,hw,hscope⟩
  have hop : (graph profile).memory? id=some operation := by
    simp [ExecutionGraph.memory?,he,hm]
  rcases actual_memory_operations profile id operation hop with ⟨_,rfl⟩ | ⟨_,rfl⟩ |
      ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨site,hs,he,rfl⟩
  all_goals cases hw
  all_goals cases hscope

theorem no_mbarrier (profile : MachineProfile) (id : Nat) : (graph profile).mbarrier? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.mbarrier?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.mbarrier?,fixtureKind]

theorem no_proxy_fence (profile : MachineProfile) (id : Nat) : (graph profile).proxyFence? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.proxyFence?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.proxyFence?,fixtureKind]

theorem no_wgmma_issue (profile : MachineProfile) (id : Nat) : (graph profile).wgmmaIssue? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.wgmmaIssue?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.wgmmaIssue?,fixtureKind]

theorem no_wgmma_control (profile : MachineProfile) (id : Nat) : (graph profile).wgmmaControl? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.wgmmaControl?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.wgmmaControl?,fixtureKind]

theorem no_barrier_arrival (profile : MachineProfile) (id : Nat) : (graph profile).barrierArrival? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.barrierArrival?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.barrierArrival?,fixtureKind,Event.barrierArrival?]

theorem no_barrier_return (profile : MachineProfile) (id : Nat) : (graph profile).barrierReturn? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.barrierReturn?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.barrierReturn?,fixtureKind,Event.barrierReturn?]

theorem no_shuffle (profile : MachineProfile) (id : Nat) : (graph profile).shuffle? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.shuffle?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.shuffle?,fixtureKind,Event.shuffle?]

theorem no_mma16816 (profile : MachineProfile) (id : Nat) : (graph profile).mma16816? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.mma16816?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.mma16816?,fixtureKind]

theorem no_ld_matrix (profile : MachineProfile) (id : Nat) : (graph profile).ldMatrix? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.ldMatrix?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.ldMatrix?,fixtureKind]

theorem no_placement_read (profile : MachineProfile) (id : Nat) : (graph profile).placementRead? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.placementRead?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.placementRead?,fixtureKind]

#print axioms po_forward





theorem selected_source_of_write (profile : MachineProfile) (write : Nat)
    (byte : PhysicalByte) (value : SymbolicByte)
    (hw : (graph profile).toByteGraph.writes write byte value) :
    selectedSource byte=.event write := by
  rcases actual_write_location profile write byte value hw with ⟨rfl,i,hbyte,_⟩ | ⟨rfl,i,hbyte,_⟩
  all_goals subst byte
  all_goals simp [selectedSource]

theorem rf_event_cases (profile : MachineProfile) (byte : PhysicalByte) (write read : Nat)
    (h : (graph profile).rf byte (.event write) read) :
    (write=8 ∧ byte.allocation=2) ∨ (write=4 ∧ byte.allocation=1) := by
  have hh := h.1
  change WriteSource.event write=selectedSource byte at hh
  by_cases hb : byte.allocation=2
  · left
    exact ⟨by simpa [selectedSource,hb] using hh,hb⟩
  · by_cases hc : byte.allocation=1
    · right
      exact ⟨by simpa [selectedSource,hb,hc] using hh,hc⟩
    · simp [selectedSource,hb,hc] at hh

theorem rf_event_forward (profile : MachineProfile) (byte : PhysicalByte) (write read : Nat)
    (h : (graph profile).rf byte (.event write) read) : write < read := by
  have hcases := rf_event_cases profile byte write read h
  obtain ⟨value,hr⟩ := h.2
  rcases actual_read_cases profile read byte value hr with ⟨rfl,hp⟩ | ⟨rfl,hp⟩ | ⟨site,hs,he,hp⟩
  · obtain ⟨i,hbyte,_⟩ := source_physical_index byte value hp
    have ha : byte.allocation=0 := congrArg PhysicalByte.allocation hbyte
    rcases hcases with ⟨_,hb⟩ | ⟨_,hb⟩ <;> omega
  · obtain ⟨i,hbyte,_⟩ := load_physical_index byte value hp
    have ha : byte.allocation=1 := congrArg PhysicalByte.allocation hbyte
    rcases hcases with ⟨_,hb⟩ | ⟨rfl,_⟩ <;> omega
  · have ho := event_ordinals profile read _ he
    have hi : 11 ≤ read := by simpa [ordinalShape,observerEvent] using ho
    rcases hcases with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega

theorem observation_forward (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).toByteGraph.Observation (graph profile).po x y) : x < y := by
  induction h with
  | direct _ hr =>
    obtain ⟨byte,hr⟩ := hr
    exact rf_event_forward profile byte _ _ hr
  | throughRMW _ _ _ ihFirst ihLast => exact Nat.lt_trans ihFirst ihLast

theorem from_read_empty (profile : MachineProfile) (byte : PhysicalByte) (read write : Nat) :
    ¬(graph profile).toByteGraph.fr byte read write := by
  rintro ⟨source,hrf,hco⟩
  obtain ⟨rfl,id,v,heq,hw⟩ := hco
  cases heq
  have hsource := selected_source_of_write profile write byte v hw
  have h := hrf.1
  change WriteSource.initial=selectedSource byte at h
  rw [hsource] at h
  cases h

theorem single_copy (profile : MachineProfile) :
    (graph profile).toByteGraph.SingleCopyAtomicity (graph profile).po := by
  intro read write byte other source _ _ ⟨value,hw⟩ _ hco hother
  have hs : source=.initial := hco.1
  subst source
  have hsource := selected_source_of_write profile write other value hw
  have h := hother.1
  change WriteSource.initial=selectedSource other at h
  rw [hsource] at h
  cases h

theorem rmw_atomicity (profile : MachineProfile) :
    (graph profile).toByteGraph.RMWAtomicity (graph profile).po := by
  intro atom write byte other source _ _ _ _ hco
  cases hco.1
theorem coherence_comparability (profile : MachineProfile) :
    (graph profile).toByteGraph.CoherenceComparability (graph profile).po := by
  intro byte x y a b hne hx hy _
  exact False.elim (hne (writes_unique_per_byte profile x y byte a b hx hy))
theorem coherence_races (profile : MachineProfile) (cause : PhysicalByte → Rel Nat) :
    (graph profile).toByteGraph.CoherenceRaceFreedom (graph profile).po cause := by
  intro byte x y _
  constructor <;> intro hco <;> cases hco.1

theorem communication_forward (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).toByteGraph.communication x y) : x < y := by
  obtain ⟨byte,h⟩ := h
  rcases h with hrf | hco | hfr
  · exact rf_event_forward profile byte x y hrf
  · cases hco.1
  · exact False.elim (from_read_empty profile byte x y hfr.2)

theorem sc_per_location (profile : MachineProfile) :
    (graph profile).toByteGraph.SCPerLocation (graph profile).po := by
  intro slice _ id hpath
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r := fun x y : Nat => x < y) (fun {_ _ _} a b => Nat.lt_trans a b)
  apply Rel.tc_mono (s := fun x y : Nat => x < y) _ hpath
  rintro x y ⟨_,h,_⟩
  rcases h with hpo | ⟨_,hcommunication⟩
  · exact po_forward profile x y hpo
  · exact communication_forward profile x y hcommunication

#print axioms rf_event_forward
#print axioms from_read_empty
#print axioms sc_per_location

theorem completion_forward (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).completionSW x y) : x < y := by
  rcases h with ⟨a,b,p,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨a,b,launch,address,hx,hy,ho,hk,hbo,_⟩ |
    ⟨a,b,p,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨a,b,issuer,instruction,agent,slot,launch,hx,hy,ho,hbo,hbk,_⟩
  all_goals
    have hxs := event_ordinals profile x a hx
    have hys := event_ordinals profile y b hy
    simp_all [ordinalShape]
  all_goals omega

theorem no_proxy_event (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (fence : ProxyFence) (he : (graph profile).event? id=some event) :
    event.kind ≠ .proxyFence fence := by
  have hk := kind_inventory profile id event he
  intro h
  simp [h,fixtureKind] at hk

theorem no_release_pattern (profile : MachineProfile) (first write : Nat) :
    ¬(graph profile).ordinaryReleasePattern first write := by
  rintro (⟨_,hw,_⟩ | ⟨_,hw,_⟩) <;> exact no_strong_write profile write hw

theorem no_async_release_pattern (profile : MachineProfile) (first write : Nat) :
    ¬(graph profile).asyncReleasePattern first write := by
  rintro ⟨_,_,_,hw,_⟩
  exact no_strong_write profile write hw

theorem ordinary_sw_is_completion (profile : MachineProfile) (barriers : BarrierMatching) (x y : Nat)
    (h : (graph profile).ordinarySW barriers x y) : (graph profile).completionSW x y := by
  rcases h with hsc | hbarrier | hrelease | hcompletion
  · cases hsc
  · obtain ⟨a,b,p,q,ua,ub,hx,hy,ho,hbo,hk,_⟩ := hbarrier
    have hc := kind_inventory profile x a hx
    simp [hk,fixtureKind] at hc
  · obtain ⟨write,read,hr,_⟩ := hrelease
    exact False.elim (no_release_pattern profile x write hr)
  · exact hcompletion

theorem actual_async_issue (profile : MachineProfile) (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (h : (graph profile).asyncIssue? id=some (point,record)) :
    id=2 ∧ point=⟨thread,1,0,0⟩ ∧ record=⟨⟨thread,1,0⟩,.group .copy⟩ := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.asyncIssue?,he] at h
  | some event =>
    rcases event_partition profile id event he with ⟨hi,hp⟩ | ⟨_,site,_,rfl⟩
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hp
      all_goals cases hp
      all_goals simp [ExecutionGraph.asyncIssue?,he,loadEvent,storeEvent] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,rfl,rfl⟩
    · simp [ExecutionGraph.asyncIssue?,he,observerEvent] at h

theorem async_effect_bounds (profile : MachineProfile) (issue effect : Nat)
    (h : (graph profile).asyncEffectOf issue effect) : 3 ≤ effect ∧ effect ≤ 4 := by
  obtain ⟨point,record,event,hi,he,hid⟩ := h
  have hs := event_ordinals profile effect event he
  cases ho : event.origin <;> simp [ho,EventOrigin.asyncIdentity?] at hid
  simpa [ordinalShape,ho] using hs

theorem async_issue_cases (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).asyncIssueOrder x y) : x=2 ∧ (y=3 ∨ y=4) := by
  have hb := async_effect_bounds profile x y h.1
  obtain ⟨⟨point,record,event,hi,he,hid⟩,_,_⟩ := h
  have hx := (actual_async_issue profile x point record hi).1
  exact ⟨hx,by omega⟩

theorem copy_read_write_cases (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).copyReadWriteOrder x y) : x=3 ∧ y=4 := by
  obtain ⟨issue,point,record,readOp,writeOp,hi,hfamily,hrEff,hwEff,hne,hr,hread,hw,hwrite⟩ := h
  have hx := async_effect_bounds profile issue x hrEff
  have hy := async_effect_bounds profile issue y hwEff
  have heqx : x=3 := by
    rcases actual_memory_operations profile x readOp hr with ⟨hid,_⟩ | ⟨_,rfl⟩ |
        ⟨hid,_⟩ | ⟨hid,_⟩ | ⟨site,hs,he,_⟩
    · exact hid
    · cases hread
    · omega
    · omega
    · have ho := event_ordinals profile x _ he
      have hb : 11 ≤ x := by simpa [ordinalShape,observerEvent] using ho
      omega
  have heqy : y=4 := by
    rcases actual_memory_operations profile y writeOp hw with ⟨_,rfl⟩ | ⟨hid,_⟩ |
        ⟨_,rfl⟩ | ⟨hid,_⟩ | ⟨site,hs,he,rfl⟩
    · cases hwrite
    · exact hid
    · cases hwrite
    · omega
    · cases hwrite
  exact ⟨heqx,heqy⟩


theorem copy_order_forward (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (x y : Nat) (h : (graph profile).copyAwareOrder barriers matching x y) : x < y := by
  rcases h with hordinary | hrelease | hmbarrier | hissue | hcopy | hgroup
  · exact completion_forward profile x y (ordinary_sw_is_completion profile barriers x y hordinary)
  · obtain ⟨write,read,hr,_⟩ := hrelease
    rcases hr with hr | hr
    · exact False.elim (no_release_pattern profile x write hr)
    · exact False.elim (no_async_release_pattern profile x write hr)
  · obtain ⟨object,ai,wi,ar,wr,wait,state,_,_,_,hr,_⟩ := hmbarrier
    rw [no_mbarrier] at hr
    cases hr
  · obtain ⟨rfl,h⟩ := async_issue_cases profile x y hissue
    rcases h with rfl | rfl <;> decide
  · obtain ⟨rfl,rfl⟩ := copy_read_write_cases profile x y hcopy
    decide
  · obtain ⟨issue,point,waitRecord,operation,_,heffect,hw,_⟩ := hgroup
    have hy := (actual_async_wait profile y point waitRecord hw).1
    have hx := async_effect_bounds profile issue x heffect
    omega
theorem copy_base_forward (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (x y : Nat) (h : (graph profile).copyAwareBaseCausality barriers matching x y) : x < y := by
  induction h with
  | edge h =>
    rcases h with hpo | hcopy
    · exact po_forward profile _ _ hpo
    · exact copy_order_forward profile barriers matching _ _ hcopy
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hpo | hcopy
    · exact po_forward profile _ _ hpo
    · exact copy_order_forward profile barriers matching _ _ hcopy

theorem no_wgmma_proxy_order (profile : MachineProfile) (x y : Nat) :
    ¬(graph profile).wgmmaProxyFenceOrder x y := by
  rintro ⟨operation,event,fence,memory,access,_,he,hkind,_⟩
  exact no_proxy_event profile x event fence he hkind

theorem base_forward (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (x y : Nat) (h : (graph profile).wgmmaAwareBaseCausality barriers matching x y) : x < y := by
  induction h with
  | edge h =>
    rcases h with hcopy | hfence
    · exact copy_base_forward profile barriers matching _ _ hcopy
    · exact False.elim (no_wgmma_proxy_order profile _ _ hfence)
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hcopy | hfence
    · exact copy_base_forward profile barriers matching _ _ hcopy
    · exact False.elim (no_wgmma_proxy_order profile _ _ hfence)

theorem no_directional_fences (profile : MachineProfile) (release acquire : Nat) (ax ay : ByteAddress) :
    ¬(graph profile).directionalProxyFences release acquire ax ay := by
  rintro ⟨rp,ap,rf,af,hr,_⟩
  rw [no_proxy_fence] at hr
  cases hr

theorem no_source_bridge (profile : MachineProfile) (base : Rel Nat) (byte : PhysicalByte)
    (x fence : Nat) (proxy : Proxy) : ¬(graph profile).sourceProxyBridge base byte x fence proxy := by
  rintro ⟨event,record,source,he,hkind,_⟩
  exact no_proxy_event profile fence event record he hkind

theorem no_destination_bridge (profile : MachineProfile) (base : Rel Nat) (byte : PhysicalByte)
    (fence y : Nat) (proxy : Proxy) : ¬(graph profile).destinationProxyBridge base byte fence y proxy := by
  rintro ⟨event,record,destination,he,hkind,_⟩
  exact no_proxy_event profile fence event record he hkind

theorem proxy_base_forward (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (graph profile).proxyPreservedBaseFor
      ((graph profile).wgmmaAwareBaseCausality barriers matching) byte x y) : x < y := by
  rcases h with (hbidirectional | hdirectional) | hcompletion
  · obtain ⟨ax,ay,px,py,_,_,_,_,hpath⟩ := hbidirectional
    rcases hpath with ⟨_,_,_,hb⟩ | ⟨_,_,_,hb⟩ |
      ⟨_,fence,hbridge,_⟩ | ⟨_,fence,hbridge,_⟩ | ⟨fence,last,hbridge,_⟩
    · exact base_forward profile barriers matching x y hb
    · exact base_forward profile barriers matching x y hb
    · exact False.elim (no_source_bridge profile _ byte x fence px hbridge)
    · exact False.elim (no_destination_bridge profile _ byte fence y py hbridge)
    · exact False.elim (no_source_bridge profile _ byte x fence px hbridge)
  · obtain ⟨ax,ay,release,acquire,_,_,_,_,hf,_⟩ := hdirectional
    exact False.elim (no_directional_fences profile release acquire ax ay hf)
  · obtain ⟨ax,ay,px,py,first,finish,_,_,_,_,_,hbefore,hcomp,hafter⟩ := hcompletion
    have hleft : x ≤ first := by
      rcases hbefore with h | h
      · omega
      · exact Nat.le_of_lt (base_forward profile barriers matching x first h)
    have hright : finish ≤ y := by
      rcases hafter with h | h
      · omega
      · exact Nat.le_of_lt (base_forward profile barriers matching finish y h)
    have hmiddle := completion_forward profile first finish hcomp
    omega

theorem cause_forward (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (graph profile).wgmmaAwareCause barriers matching byte x y) : x < y := by
  have hbase := ((graph profile).wgmmaAwareCause_iff_copy_waits_only
    barriers matching (no_mbarrier profile) (only_copy_wait profile) byte x y).mp h
  rcases hbase with h | ⟨middle,ho,h⟩
  · exact proxy_base_forward profile barriers matching byte x y h
  · exact Nat.lt_trans (observation_forward profile x middle ho)
      (proxy_base_forward profile barriers matching byte middle y h)



theorem coherence_axiom (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.CoherenceAxiom ((graph profile).wgmmaAwareCause barriers matching) := by
  intro x y byte a b hx hy hc
  have heq := writes_unique_per_byte profile x y byte a b hx hy
  have hlt := cause_forward profile barriers matching byte x y hc
  omega

theorem causality_read_before_write (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.CausalityReadBeforeWrite ((graph profile).wgmmaAwareCause barriers matching) := by
  intro read write byte _ _ hc hrf
  have hforward := cause_forward profile barriers matching byte read write hc
  have hback := rf_event_forward profile byte write read hrf
  omega

theorem causality_write_before_read (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.CausalityWriteBeforeRead ((graph profile).wgmmaAwareCause barriers matching) := by
  intro write read byte source value hw _ _ hco hrf
  have hs : source=.initial := hco.1
  subst source
  have hsource := selected_source_of_write profile write byte value hw
  have h := hrf.1
  change WriteSource.initial=selectedSource byte at h
  rw [hsource] at h
  cases h

theorem constructed_memory_axioms (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.MemoryAxioms (graph profile).po
      ((graph profile).wgmmaAwareCause barriers matching) := by
  intro _
  exact ⟨read_source_law profile _ _,value_agreement profile _ _,coherence_structure profile,
    coherence_comparability profile,coherence_races profile _,coherence_axiom profile barriers matching,
    single_copy profile,rmw_atomicity profile,sc_per_location profile,
    causality_read_before_write profile barriers matching,causality_write_before_read profile barriers matching⟩

#print axioms cause_forward
#print axioms constructed_memory_axioms

theorem observer_allocation (site : GlobalObservationSite) (hs : site ∈ observationSites) :
    site.physical.allocation=0 ∨ site.physical.allocation=2 := by
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact Or.inr rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact Or.inl rfl

theorem store_memory (profile : MachineProfile) :
    (graph profile).memory? 8=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some storeAccess⟩ := by
  unfold ExecutionGraph.memory?
  rw [prefix_event profile 8 (by decide)]
  rfl

theorem exit_event (profile : MachineProfile) :
    (graph profile).event? 9=some ⟨.program ⟨thread,6,0,0⟩,.threadExit⟩ := by
  rw [prefix_event profile 9 (by decide)]
  rfl

theorem end_event (profile : MachineProfile) :
    (graph profile).event? 10=some ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ := by
  rw [prefix_event profile 10 (by decide)]
  rfl

theorem store_to_observer (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (id : Nat) (site : GlobalObservationSite) (hs : site ∈ observationSites)
    (he : (graph profile).event? id=some (observerEvent geometry.launch site (observedValues site.physical)))
    (byte : PhysicalByte) (written : SymbolicByte)
    (hw : storeAccess.atPhysical memory.layout byte written) (hsite : byte=site.physical) :
    (graph profile).wgmmaAwareCause barriers matching byte 8 id := by
  let g := graph profile
  obtain ⟨address,hv,hl⟩ := hw
  have hc : storeAccess.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hm := store_memory profile
  have hr : g.memory? id=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => observedValues site.physical⟩,none⟩ := by
    simp [g,ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  have hsiteLayout : memory.layout site.address=some byte := by
    rw [hsite]
    exact observationDomain.resolved site hs
  have hcontains : (singletonFootprint site.address).contains site.address := by
    simp [Footprint.contains,singletonFootprint]
  have hstoreAddress : g.accessesAddress 8 address byte :=
    ⟨hl,_,storeAccess,hm,Or.inr rfl,hc⟩
  have hreadAddress : g.accessesAddress id site.address byte :=
    ⟨hsiteLayout,_,⟨singletonFootprint site.address,fun _ => observedValues site.physical⟩,
      hr,Or.inl rfl,hcontains⟩
  have hpo : g.po 8 9 := by
    refine ⟨⟨thread,5,0,0⟩,⟨thread,6,0,0⟩,?_,?_,rfl,by decide⟩
    · unfold ExecutionGraph.programPoint
      rw [prefix_event profile 8 (by decide)]
      rfl
    · simp [ExecutionGraph.programPoint,g,exit_event,Event.programPoint,EventOrigin.programPoint]
  have hfinish : g.completionSW 9 10 :=
    Or.inl ⟨_,_,⟨thread,6,0,0⟩,geometry.launch,exit_event profile,end_event profile,rfl,rfl,rfl,rfl,rfl⟩
  have hobserve : g.completionSW 10 id :=
    Or.inr (Or.inl ⟨_,_,geometry.launch,site.address,end_event profile,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have hord := g.completion_cause_from_exit barriers byte 8 9 10 id address site.address .generic .generic
    hstoreAddress hreadAddress ⟨_,hm,rfl⟩ ⟨_,hr,rfl⟩ (by decide) hpo hfinish hobserve
  exact g.copy_aware_cause_subset_wgmma_cause barriers matching byte
    (g.ordinary_cause_subset_copy_aware_cause barriers matching byte hord)

theorem observer_not_racing (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (id : Nat) (site : GlobalObservationSite) (hs : site ∈ observationSites)
    (he : (graph profile).event? id=some (observerEvent geometry.launch site (observedValues site.physical))) :
    ∀ other,¬(graph profile).toByteGraph.dataRace (graph profile).po
        ((graph profile).wgmmaAwareCause barriers matching) id other ∧
      ¬(graph profile).toByteGraph.dataRace (graph profile).po
        ((graph profile).wgmmaAwareCause barriers matching) other id := by
  let g := graph profile
  have hm : g.memory? id=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => observedValues site.physical⟩,none⟩ := by
    simp [g,ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte written hw
    obtain ⟨operation,hop,access,hwrite,_⟩ := hw
    have heq := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hwrite
  · intro byte value hr write written hw
    obtain ⟨operation,hop,access,hread,hphysical⟩ := hr
    have heq := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hread
    have hphysical := observer_physical_value site hs byte value hphysical
    rcases actual_write_cases profile write byte written hw with ⟨rfl,hcopy⟩ | ⟨rfl,hstore⟩
    · obtain ⟨i,hi,_⟩ := copy_physical_index byte written hcopy
      have ha := congrArg PhysicalByte.allocation hi
      have hb := congrArg PhysicalByte.allocation hphysical.1
      change byte.allocation=1 at ha
      change byte.allocation=site.physical.allocation at hb
      have hg := observer_allocation site hs
      omega
    · exact store_to_observer profile barriers matching id site hs he byte written hstore hphysical.1

def WordOperation (operation : MemoryOperation SymbolicByte) : Prop :=
  operation.wellFormed ∧ ∀ access,(operation.read=some access ∨ operation.write=some access) →
    access.footprint.size=8 ∧ access.footprint.base.toNat%8=0

theorem word_load (access : MemoryAccess SymbolicByte)
    (hsize : access.footprint.size=8) (halign : access.footprint.base.toNat%8=0) :
    WordOperation ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some access,none⟩ := by
  constructor
  · exact ⟨(by simp [MemoryAttributes.wellFormed]),⟨access,rfl⟩,rfl,(by exact (by decide : MemorySemantics.weak ≠ .release)),(by exact (by decide : MemorySemantics.weak ≠ .acqRel))⟩
  · intro other h
    rcases h with h | h
    · cases h
      exact ⟨hsize,halign⟩
    · cases h

theorem word_store (access : MemoryAccess SymbolicByte)
    (hsize : access.footprint.size=8) (halign : access.footprint.base.toNat%8=0) :
    WordOperation ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some access⟩ := by
  constructor
  · exact ⟨(by simp [MemoryAttributes.wellFormed]),rfl,⟨access,rfl⟩,(by exact (by decide : MemorySemantics.weak ≠ .acquire)),(by exact (by decide : MemorySemantics.weak ≠ .acqRel))⟩
  · intro other h
    rcases h with h | h
    · cases h
    · cases h
      exact ⟨hsize,halign⟩

theorem words_or_observers (profile : MachineProfile) (id : Nat) (operation : MemoryOperation SymbolicByte)
    (hm : (graph profile).memory? id=some operation) :
    WordOperation operation ∨
      (∃ site ∈ observationSites,(graph profile).event? id=some
        (observerEvent geometry.launch site (observedValues site.physical))) := by
  rcases actual_memory_operations profile id operation hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ |
      ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨site,hs,he,rfl⟩
  · exact Or.inl (word_load sourceAccess rfl (by decide))
  · exact Or.inl (word_store copyAccess rfl (by decide))
  · exact Or.inl (word_load loadAccess rfl (by decide))
  · exact Or.inl (word_store storeAccess rfl (by decide))
  · exact Or.inr ⟨site,hs,he⟩

theorem no_mixed_size_race (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.noMixedSizeRace (graph profile).po
      ((graph profile).wgmmaAwareCause barriers matching) := by
  intro x y hrace
  have hcopy := hrace
  obtain ⟨byte,hconflict,_,_,_⟩ := hcopy
  obtain ⟨mx,ny,ax,ay,hm,hn,_,_,_⟩ := hconflict.2.1
  rcases words_or_observers profile x mx hm with hx | ⟨site,hs,he⟩
  · rcases words_or_observers profile y ny hn with hy | ⟨site,hs,he⟩
    · exact ByteGraph.uniformSize_of_aligned_overlap (graph profile).toByteGraph x y mx ny 8
        hm hn hx.1 hy.1 hx.2 hy.2 hconflict.2.1
    · exact False.elim ((observer_not_racing profile barriers matching y site hs he x).2 hrace)
  · exact False.elim ((observer_not_racing profile barriers matching x site hs he y).1 hrace)

theorem constructed_enabled_memory (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.EnabledMemoryLaws (graph profile).po
      ((graph profile).wgmmaAwareCause barriers matching) :=
  constructed_memory_axioms profile barriers matching (no_mixed_size_race profile barriers matching)

#print axioms no_mixed_size_race
#print axioms constructed_enabled_memory




theorem ownership (profile : MachineProfile) : (graph profile).eventOwnership := by
  intro id event he
  rcases event_partition profile id event he with ⟨hi,hp⟩ | ⟨_,site,_,rfl⟩
  · have hm := List.mem_of_getElem? hp
    rw [prefix_inventory] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals intro operation hmem
    all_goals simp only [Event.memory?,loadEvent,storeEvent] at hmem
    all_goals cases hmem
    all_goals rfl
  · intro operation hmem
    cases hmem
    rfl

theorem program_identity (profile : MachineProfile) : (graph profile).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  change (((observedExecution profile).events).filterMap Event.programPoint).Nodup
  rw [observed_events,List.filterMap_append]
  have hobs : (observationSites.map
      (fun site => observerEvent geometry.launch site (observedValues site.physical))).filterMap
      Event.programPoint=[] := by
    simp [List.filterMap_map,Function.comp_def,observerEvent,Event.programPoint,EventOrigin.programPoint]
  rw [hobs,List.append_nil]
  decide

theorem async_event_id (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event)
    (ha : event.origin.asyncIdentity?.isSome) : id=3 ∨ id=4 := by
  have hs := event_ordinals profile id event he
  cases ho : event.origin <;> simp [ho,EventOrigin.asyncIdentity?] at ha
  simp [ordinalShape,ho] at hs
  omega

theorem async_origin_slots (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (issuer : ThreadId) (instruction agent slot : Nat)
    (he : (graph profile).event? id=some event)
    (ho : event.origin=.asynchronous issuer instruction agent slot) :
    (id=3 ∧ slot=0) ∨ (id=4 ∧ slot=1) := by
  have ha : event.origin.asyncIdentity?.isSome := by simp [ho,EventOrigin.asyncIdentity?]
  rcases async_event_id profile id event he ha with rfl | rfl
  all_goals rw [prefix_event profile _ (by decide)] at he
  all_goals cases he
  all_goals cases ho
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem async_slots (profile : MachineProfile) : (graph profile).uniqueAsyncOrigins := by
  intro x y first last issuer instruction agent slot hx hy hfirst hlast
  rcases async_origin_slots profile x first issuer instruction agent slot hx hfirst with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  all_goals
    rcases async_origin_slots profile y last issuer instruction agent slot hy hlast with ⟨rfl,hy⟩ | ⟨rfl,hy⟩
    all_goals first | rfl | omega

theorem read_effect (profile : MachineProfile) : (graph profile).asyncEffectOf 2 3 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩,
    ⟨.asynchronous thread 1 0 0,.memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some sourceAccess,none⟩⟩,?_,?_,rfl⟩
  · unfold ExecutionGraph.asyncIssue?
    rw [prefix_event profile 2 (by decide)]
    rfl
  · rw [prefix_event profile 3 (by decide)]
    rfl

theorem write_effect (profile : MachineProfile) : (graph profile).asyncEffectOf 2 4 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩,
    ⟨.asynchronous thread 1 0 1,.memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩⟩,?_,?_,rfl⟩
  · unfold ExecutionGraph.asyncIssue?
    rw [prefix_event profile 2 (by decide)]
    rfl
  · rw [prefix_event profile 4 (by decide)]
    rfl

theorem async_identities (profile : MachineProfile) : (graph profile).AsyncIdentityRules := by
  constructor
  · intro id point record hi
    obtain ⟨rfl,rfl,rfl⟩ := actual_async_issue profile id point record hi
    exact ⟨rfl,rfl⟩
  · intro a b p q ra rb ha hb _
    exact (actual_async_issue profile a p ra ha).1.trans (actual_async_issue profile b q rb hb).1.symm
  · intro id event identity he hid
    have ha : event.origin.asyncIdentity?.isSome := by rw [hid]; rfl
    rcases async_event_id profile id event he ha with rfl | rfl
    · exact ⟨2,read_effect profile⟩
    · exact ⟨2,write_effect profile⟩

theorem no_sc (profile : MachineProfile) (id : Nat) : ¬(graph profile).isSC id := by
  rintro ⟨event,he,scope,hkind⟩
  have hk := kind_inventory profile id event he
  simp [hkind,fixtureKind] at hk

theorem sc_structure (profile : MachineProfile) : (graph profile).SCStructure := by
  refine ⟨?_,?_,?_⟩
  · intro id hpath
    cases hpath with
    | edge he => cases he
    | tail _ he => cases he
  · intro x y he
    cases he
  · intro x y _ hx
    exact False.elim (no_sc profile x hx)

def emptyMatching : MBarrierMatching :=
  ⟨fun _ => [],fun _ _ => MBarrierLife.initial,fun _ => 0⟩

theorem barrier_protocol (profile : MachineProfile) (barriers : BarrierMatching) :
    (graph profile).FullCTABarrierRules geometry barriers := by
  constructor <;> intros <;> simp_all [ExecutionGraph.PairedBarrierReturns,no_barrier_arrival profile,no_barrier_return profile]

theorem mbarrier_protocol (profile : MachineProfile) : (graph profile).MBarrierProtocol emptyMatching := by
  constructor
  · intro object
    simp [emptyMatching]
  · intro id record hm
    rw [no_mbarrier] at hm
    cases hm
  · intros
    simp_all [ExecutionGraph.mbarrierPosition,emptyMatching]
  · intro object
    rfl
  · intros
    simp_all [ExecutionGraph.mbarrierPosition,emptyMatching]
  · intros
    simp_all [ExecutionGraph.mbarrierPosition,emptyMatching]
  · intros
    simp_all [ExecutionGraph.mbarrierPosition,emptyMatching]
  · intros
    simp_all [ExecutionGraph.mbarrierPosition,emptyMatching]

theorem mbarrier_serialization (profile : MachineProfile) (barriers : BarrierMatching) :
    ExecutionGraph.mbarrierCausalityCompatible emptyMatching
      ((graph profile).wgmmaAwareBaseCausality barriers emptyMatching) := by
  simp_all [ExecutionGraph.mbarrierCausalityCompatible,ExecutionGraph.mbarrierPosition,emptyMatching]

theorem shuffle_protocol (profile : MachineProfile) (matching : ShuffleMatching) :
    (graph profile).ShuffleRules geometry matching := by
  constructor <;> intros <;> simp_all [no_shuffle profile]

theorem mma_protocol (profile : MachineProfile) (matching : Mma16816Matching) :
    (graph profile).Mma16816Protocol geometry matching := by
  constructor <;> intros <;> simp_all [no_mma16816 profile]

theorem ldmatrix_protocol (profile : MachineProfile) (matching : LdMatrixMatching) :
    (graph profile).LdMatrixProtocol geometry matching := by
  constructor <;> intros <;> simp_all [no_ld_matrix profile]

theorem wgmma_protocol (profile : MachineProfile) (matching : WgmmaMatching) (controls : WgmmaControlMatching)
    (cause : PhysicalByte → Rel Nat) :
    (graph profile).WgmmaProtocol (execution profile) matching controls cause := by
  constructor
  · constructor <;> intros <;> simp_all [no_wgmma_issue profile]
  · constructor <;> intros <;> simp_all [no_wgmma_control profile]
  · simp [ExecutionGraph.WgmmaResultRule,no_wgmma_issue profile]

#print axioms async_identities
#print axioms mbarrier_protocol



theorem no_mbarrier_event (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (control : MBarrierRecord) (he : (graph profile).event? id=some event) :
    event.kind ≠ .mbarrier control := by
  have hk := kind_inventory profile id event he
  intro h
  simp [h,fixtureKind] at hk

theorem no_complete_tx (profile : MachineProfile) (issue complete : Nat) :
    ¬(graph profile).bulkCompleteTxOf issue complete := by
  rintro ⟨point,record,address,bytes,control,_,_,_,hm,_⟩
  rw [no_mbarrier] at hm
  cases hm

theorem bulk_protocol (profile : MachineProfile) : (graph profile).BulkCompletionProtocol := by
  constructor
  · intro issue point record address bytes hi ht
    obtain ⟨rfl,rfl,rfl⟩ := actual_async_issue profile issue point record hi
    cases ht
  · intro issue a b ha _
    exact False.elim (no_complete_tx profile issue a ha)
  · intro id event record count he _ hkind _
    exact False.elim (no_mbarrier_event profile id event record he hkind)

theorem no_copy_arrival (profile : MachineProfile) (issue arrival : Nat) :
    ¬(graph profile).copyMBarrierArrivalOf issue arrival := by
  rintro ⟨_,_,_,_,control,_,_,_,hm,_⟩
  rw [no_mbarrier] at hm
  cases hm

theorem no_copy_reserve (profile : MachineProfile) (issue reserve : Nat) :
    ¬(graph profile).copyMBarrierReserveOf issue reserve := by
  rintro ⟨_,_,_,event,_,control,_,_,he,_,_,_,hk,_⟩
  exact no_mbarrier_event profile reserve event control he hk

theorem copy_mbarrier_protocol (profile : MachineProfile) :
    (graph profile).CopyMBarrierProtocol emptyMatching := by
  constructor
  · intro issue point record address increment hi ht
    obtain ⟨rfl,rfl,rfl⟩ := actual_async_issue profile issue point record hi
    cases ht
  · intro issue a b ha _
    exact False.elim (no_copy_arrival profile issue a ha)
  · intro issue point record address hi ht
    obtain ⟨rfl,rfl,rfl⟩ := actual_async_issue profile issue point record hi
    cases ht
  · intro issue a b ha _
    exact False.elim (no_copy_reserve profile issue a ha)
  · intro issue reserve arrival _ ha
    exact False.elim (no_copy_arrival profile issue arrival ha)
  · intro id event control count drop tx noComplete token he _ hkind _
    exact False.elim (no_mbarrier_event profile id event control he hkind)
  · intro id control count hm _
    rw [no_mbarrier] at hm
    cases hm

def witness (profile : MachineProfile) : ConsistencyWitness :=
  { rf := readsFrom profile
    co := coherence profile
    sc := fun _ _ => False
    barriers := ⟨fun _ => 0⟩
    mbarriers := emptyMatching
    shuffles := ⟨fun _ => 0⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

theorem all_candidate_constraints (profile : MachineProfile) :
    CandidateConstraints (observedExecution profile) (witness profile) := by
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _ (no_placement_read profile)
      faultFree := ExecutionCandidate.complete_faultFree _ (actual_complete profile)
      ownership := ownership profile
      programPoints := program_identity profile
      asyncIdentities := async_identities profile
      asyncSlots := async_slots profile
      readsFromEndpoints := reads_from_endpoints profile
      coherenceEndpoints := coherence_endpoints profile
      scStructure := sc_structure profile
      proxyFenceForms := ?_
      fullBarrierArrivals := ?_
      fullBarrierReturns := ?_
      barriers := barrier_protocol profile (witness profile).barriers
      mbarriers := mbarrier_protocol profile
      mbarrierSerialization := mbarrier_serialization profile (witness profile).barriers
      bulkCompletion := bulk_protocol profile
      copyMBarrierCompletion := copy_mbarrier_protocol profile
      shuffles := shuffle_protocol profile (witness profile).shuffles
      mma := mma_protocol profile (witness profile).mma
      ldMatrix := ldmatrix_protocol profile (witness profile).ldMatrix
      wgmma := wgmma_protocol profile (witness profile).wgmma (witness profile).wgmmaControls
        ((witness profile).cause (observedExecution profile))
      memory := constructed_memory_axioms profile (witness profile).barriers emptyMatching }
  · intro id point fence h
    change (graph profile).proxyFence? id=some (point,fence) at h
    rw [no_proxy_fence] at h
    cases h
  · intro id point use h
    change (graph profile).barrierArrival? id=some (point,use) at h
    rw [no_barrier_arrival] at h
    cases h
  · intro id point use h
    change (graph profile).barrierReturn? id=some (point,use) at h
    rw [no_barrier_return] at h
    cases h

theorem complete_component_execution (profile : MachineProfile) :
    (observedExecution profile).execution.Complete ∧ ComponentConsistent (observedExecution profile) :=
  ⟨actual_complete profile,⟨witness profile,all_candidate_constraints profile⟩⟩


#print axioms all_candidate_constraints


theorem prefix_program_point (profile : MachineProfile) (id : Nat) (hi : id < 11) :
    (graph profile).programPoint id=(prefixEvents[id]?).bind Event.programPoint := by
  unfold ExecutionGraph.programPoint
  rw [prefix_event profile id hi]

theorem po_of_prefix (profile : MachineProfile) (x y : Nat) (px py : ProgramPoint)
    (hx : x < 11) (hy : y < 11)
    (hpx : (prefixEvents[x]?).bind Event.programPoint=some px)
    (hpy : (prefixEvents[y]?).bind Event.programPoint=some py)
    (ht : px.thread=py.thread)
    (hb : px.instruction < py.instruction ∨ px.instruction=py.instruction ∧ px.phase < py.phase) : (graph profile).po x y :=
  ⟨px,py,(prefix_program_point profile x hx).trans hpx,
    (prefix_program_point profile y hy).trans hpy,ht,hb⟩

theorem issue_present (profile : MachineProfile) :
    (graph profile).asyncIssue? 2=some (⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩) := by
  unfold ExecutionGraph.asyncIssue?
  rw [prefix_event profile 2 (by decide)]
  rfl
theorem wait_present (profile : MachineProfile) :
    (graph profile).asyncWait? 6=some (⟨thread,3,0,0⟩,⟨.copy,0,.full⟩) := by
  unfold ExecutionGraph.asyncWait?
  rw [prefix_event profile 6 (by decide)]
  rfl
theorem copy_memory (profile : MachineProfile) :
    (graph profile).memory? 4=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩ := by
  unfold ExecutionGraph.memory?
  rw [prefix_event profile 4 (by decide)]
  rfl
theorem load_memory (profile : MachineProfile) :
    (graph profile).memory? 7=some
      ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩ := by
  unfold ExecutionGraph.memory?
  rw [prefix_event profile 7 (by decide)]
  rfl
theorem commit_present (profile : MachineProfile) : (graph profile).isCommit 5 .copy :=
  ⟨_,⟨thread,2,0,0⟩,prefix_event profile 5 (by decide),rfl,rfl⟩
theorem commit_before_wait (profile : MachineProfile) : (graph profile).po 5 6 :=
  po_of_prefix profile 5 6 ⟨thread,2,0,0⟩ ⟨thread,3,0,0⟩ (by decide) (by decide) rfl rfl rfl (by decide)

theorem observed_output_is_fresh (profile : MachineProfile) (i : Fin 8) :
    (observedExecution profile).observe ⟨2,i.val⟩=inputBytes i := by
  rw [(observedExecution profile).observe_allocated 0 (BitVec.ofNat 64 i.val) ⟨2,i.val⟩
    (output_site_resolves i)]
  change observedValues ⟨2,i.val⟩=inputBytes i
  simp [observedValues,i.isLt]
  rfl

theorem load_reads_actual_copy (profile : MachineProfile) (i : Fin 8) :
    (graph profile).rf ⟨1,i.val⟩ (.event 4) 7 :=
  ⟨rfl,freshBytes i,actual_load_byte profile i⟩

theorem only_commit (profile : MachineProfile) (id : Nat)
    (h : (graph profile).isCommit id .copy) : id=5 := by
  obtain ⟨event,point,he,ho,hk⟩ := h
  rcases event_partition profile id event he with ⟨hi,hp⟩ | ⟨_,site,_,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 ∨ id=10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hp
    all_goals cases hp
    all_goals first | rfl | cases hk
  · cases hk

theorem copy_first_commit (profile : MachineProfile) : (graph profile).firstCommit .copy 2 5 := by
  refine ⟨commit_present profile,
    po_of_prefix profile 2 5 ⟨thread,1,0,0⟩ ⟨thread,2,0,0⟩ (by decide) (by decide) rfl rfl rfl (by decide),?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  have hm := only_commit profile middle hcommit
  subst middle
  exact (graph profile).po_irreflexive 5 hafter

theorem commit_ranks (profile : MachineProfile) :
    (graph profile).commitsBefore .copy 5=0 ∧
    (graph profile).commitsBefore .copy 6=1 := by
  classical
  have hlen : (graph profile).events.length=27 := by
    change (observedExecution profile).events.length=27
    rw [observed_events]
    rfl
  have hzero : ∀ id,decide ((graph profile).isCommit id .copy ∧ (graph profile).po id 5)=false := by
    intro id
    apply decide_eq_false
    rintro ⟨hc,hpo⟩
    have he := only_commit profile id hc
    subst id
    exact (graph profile).po_irreflexive 5 hpo
  have hone : ∀ id,decide ((graph profile).isCommit id .copy ∧ (graph profile).po id 6)=decide (id=5) := by
    intro id
    congr 1
    apply propext
    constructor
    · intro h
      exact only_commit profile id h.1
    · rintro rfl
      exact ⟨commit_present profile,commit_before_wait profile⟩
  constructor
  · simp only [ExecutionGraph.commitsBefore,hzero,List.filter_false,List.length_nil]
  · simp only [ExecutionGraph.commitsBefore,hone,hlen]
    decide

theorem wait_requires_copy (profile : MachineProfile) : (graph profile).requiredGroup 2 6 := by
  refine ⟨⟨thread,1,0,0⟩,⟨⟨thread,1,0⟩,.group .copy⟩,
    ⟨thread,3,0,0⟩,⟨.copy,0,.full⟩,5,issue_present profile,wait_present profile,rfl,
    copy_first_commit profile,commit_before_wait profile,?_⟩
  rw [(commit_ranks profile).1,(commit_ranks profile).2]
  decide

theorem copy_completed (profile : MachineProfile) : (graph profile).copyGroupCompletionOrder 4 6 :=
  ⟨⟨2,⟨thread,3,0,0⟩,⟨.copy,0,.full⟩,
    ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩,
    wait_requires_copy profile,write_effect profile,wait_present profile,copy_memory profile,Or.inl rfl⟩,
    ⟨thread,3,0,0⟩,⟨.copy,0,.full⟩,wait_present profile,rfl⟩

theorem completed_copy_to_load (profile : MachineProfile) (barriers : BarrierMatching)
    (matching : MBarrierMatching) (i : Fin 8) :
    (graph profile).wgmmaAwareCause barriers matching ⟨1,i.val⟩ 4 7 := by
  have hm : (graph profile).memory? 4=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩ := copy_memory profile
  have hn : (graph profile).memory? 7=some
      ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩ := load_memory profile
  have hw : (graph profile).accessesAddress 4 (copyAccess.footprint.byteAt i) ⟨1,i.val⟩ :=
    ⟨shared_byte_resolves i,_,copyAccess,hm,Or.inr rfl,copyAccess.footprint.at_mem i⟩
  have hr : (graph profile).accessesAddress 7 (copyAccess.footprint.byteAt i) ⟨1,i.val⟩ :=
    ⟨shared_byte_resolves i,_,loadAccess,hn,Or.inl rfl,copyAccess.footprint.at_mem i⟩
  have hc := (graph profile).copy_cause_after_group_wait barriers ⟨1,i.val⟩ 4 6 7
    (copyAccess.footprint.byteAt i) hw hr ⟨_,hm,rfl⟩ ⟨_,hn,rfl⟩
    (copy_completed profile) (po_of_prefix profile 6 7 ⟨thread,3,0,0⟩ ⟨thread,4,0,0⟩
      (by decide) (by decide) rfl rfl rfl (by decide))
  exact (graph profile).copy_aware_cause_subset_wgmma_cause barriers matching _
    ((graph profile).copy_cause_subset_copy_aware_cause barriers matching _ hc)

theorem complete_joint_synchronized_output_exists (profile : MachineProfile) :
    ∃ (e : ObservedExecution (kernel profile)) (w : ConsistencyWitness),
      e.execution.Complete ∧ CandidateConstraints e w ∧
      (w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e) ∧
      (∀ i : Fin 8,(w.graph e).rf ⟨1,i.val⟩ (.event 4) 7 ∧
        w.cause e ⟨1,i.val⟩ 4 7 ∧ e.observe ⟨2,i.val⟩=inputBytes i) ∧
      e.observe ⟨2,0⟩ ≠ initialBytes ⟨1,0⟩ := by
  refine ⟨observedExecution profile,witness profile,actual_complete profile,all_candidate_constraints profile,
    no_mixed_size_race profile (witness profile).barriers emptyMatching,?_,?_⟩
  · intro i
    exact ⟨load_reads_actual_copy profile i,
      completed_copy_to_load profile (witness profile).barriers emptyMatching i,observed_output_is_fresh profile i⟩
  · rw [observed_output_is_fresh profile ⟨0,by decide⟩]
    intro h
    have hs : initialBytes ⟨1,0⟩=staleBytes ⟨0,by decide⟩ := by simp [initialBytes]
    exact stale_output_nonzero (hs.symm.trans h.symm)

#print axioms wait_requires_copy
#print axioms complete_joint_synchronized_output_exists

end PTX.Tests.CpAsyncSynchronizedExecution
