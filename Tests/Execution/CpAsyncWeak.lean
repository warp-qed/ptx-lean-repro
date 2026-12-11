import Common.Proof



/- A constructive unsynchronized eight-byte copy consumer accepted by the
current component assembly. Its same-graph witness proves no mixed-size
race, a real uniform race, and stale output. Full paper Consistent, source/ABI
admission, UB/hardware correspondence and application migration remain open. -/
namespace PTX.Tests.CpAsyncWeakExecution
open PTX.Model

def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def coord : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
   ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def thread : ThreadId := geometry.threadId coord
def state : MachineState := MachineState.initial geometry coord
def memory : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun a =>
    match a.space with
    | .global 0 =>
      if a.offset.toNat < 8 then some ⟨2,a.offset.toNat⟩
      else if 16 ≤ a.offset.toNat ∧ a.offset.toNat < 24 then some ⟨0,a.offset.toNat-16⟩
      else none
    | .shared owner => if owner=thread.cta ∧ a.offset.toNat < 8 then some ⟨1,a.offset.toNat⟩ else none
    | _ => none,fun _ => none⟩
def inputBytes : Fin 8 → SymbolicByte := integerBytes 8 (0 : BitVec 64)
def staleValue : BitVec 64 := 99
def staleBytes : Fin 8 → SymbolicByte := integerBytes 8 staleValue
def sourceAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,16,8,by decide,by decide⟩,inputBytes⟩
def copyAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,0,8,by decide,by decide⟩,inputBytes⟩
def loadAccess : MemoryAccess SymbolicByte :=
  ⟨copyAccess.footprint,staleBytes⟩
def storeAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,0,8,by decide,by decide⟩,staleBytes⟩
def copySpec : CpAsyncInstruction :=
  ⟨.b8,.all,⟨.immediate (.bits 64 16),0⟩,⟨.immediate (.bits 64 0),0⟩,.full⟩
def loadSpec : ScalarLoad :=
  ⟨.unsigned .w64,.sharedCTA,⟨.weak,none,.generic⟩,0,⟨.immediate (.bits 64 0),0⟩⟩
def storeSpec : ScalarStore :=
  ⟨.unsigned .w64,.global,⟨.weak,none,.generic⟩,.register 0,⟨.immediate (.bits 64 0),0⟩⟩
def oracle : Oracle := fun q => if q=0 then .bytes 8 inputBytes else .scalar (.bits 64 staleValue)

theorem source_access_valid :
    MachineState.makeMemoryAccess memory thread .global 16 ⟨8,by decide,inputBytes⟩ 8=.ok sourceAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 16 _ 8 ⟨.global 0,16⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem copy_access_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0 ⟨8,by decide,inputBytes⟩ 8=.ok copyAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem load_access_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0 ⟨8,by decide,staleBytes⟩ 8=.ok loadAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem store_access_valid :
    MachineState.makeMemoryAccess memory thread .global 0 ⟨8,by decide,staleBytes⟩ 8=.ok storeAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 0 _ 8 ⟨.global 0,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

def afterCopy : MachineState :=
  {state with query := 1,events := state.events++cpAsyncEvents thread 1 (some sourceAccess) copyAccess}.advance
def loadEvent : Event SymbolicByte :=
  ⟨.program ⟨thread,2,0,0⟩,.memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩⟩
def storeEvent : Event SymbolicByte :=
  ⟨.program ⟨thread,3,0,0⟩,.memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some storeAccess⟩⟩
def afterLoad : MachineState :=
  ({afterCopy with query := 2,events := afterCopy.events++[loadEvent]}.advance).write 0 (.bits 64 staleValue)
def afterStore : MachineState :=
  {afterLoad with events := afterLoad.events++[storeEvent]}.advance

theorem actual_copy : state.evalCpAsync geometry coord memory oracle copySpec=.ok afterCopy := by
  have hp : paddedBytes inputBytes 8=inputBytes := by
    funext i
    simp [paddedBytes]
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

theorem actual_load : afterCopy.evalLoad geometry coord memory oracle loadSpec=.ok afterLoad := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 staleValue)=some ⟨8,by decide,staleBytes⟩ := rfl
  have ha := load_access_valid
  dsimp [thread] at ha
  simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.readOracle,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
    he,IntegerWidth.bits,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,afterCopy,state,MachineState.initial,MachineState.advance,
    oracle,loadAccess,ha,afterLoad,loadEvent,MachineState.emitMemory,MachineState.write,Except.mapError,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_store : afterLoad.evalStore geometry coord memory storeSpec=.ok afterStore := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 staleValue)=some ⟨8,by decide,staleBytes⟩ := rfl
  have ha := store_access_valid
  dsimp [thread] at ha
  simp [MachineState.evalStore,storeSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.requireTransferType,ScalarType.acceptsRegister,ScalarType.accepts,he,IntegerWidth.bits,
    ordinaryMemorySemanticsIn,ordinaryStoreWritable,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,afterLoad,afterCopy,state,MachineState.initial,MachineState.advance,
    MachineState.write,put,storeAccess,ha,afterStore,storeEvent,MachineState.emitMemory,
    pure,bind,Except.bind,Except.pure]
  rfl

def program : List Instruction :=
  [⟨none,.cpAsync copySpec⟩,⟨none,.load loadSpec⟩,⟨none,.store storeSpec⟩,⟨none,.scalar .exit⟩]

theorem run_one (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 1=afterCopy := by
  change state.step geometry coord profile memory oracle ⟨none,.cpAsync copySpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_copy]
  rfl

theorem run_two (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 2=afterLoad := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 1)=_
  rw [run_one]
  change afterCopy.step geometry coord profile memory oracle ⟨none,.load loadSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_load]
  rfl

theorem run_three (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory oracle 3=afterStore := by
  change MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 2)=_
  rw [run_two]
  change afterLoad.step geometry coord profile memory oracle ⟨none,.store storeSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_store]
  rfl

theorem run_four_exits (profile : MachineProfile) :
    (MachineState.run program geometry coord profile memory oracle 4).status=.exited := by
  change (MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 3)).status=_
  rw [run_three]
  rfl

theorem run_four_events (profile : MachineProfile) :
    (MachineState.run program geometry coord profile memory oracle 4).events=
      afterStore.events++[⟨.program ⟨thread,4,0,0⟩,.threadExit⟩] := by
  change (MachineState.tick program geometry coord profile memory oracle
    (MachineState.run program geometry coord profile memory oracle 3)).events=_
  rw [run_three]
  rfl

#print axioms actual_copy
#print axioms actual_load
#print axioms actual_store
#print axioms run_four_exits


theorem only_thread (t : ThreadCoord geometry) : t=coord := by
  rcases t with ⟨⟨bx,byy,bz⟩,⟨tx,ty,tz⟩⟩
  have hbx : bx=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have hby : byy=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have hbz : bz=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have htx : tx=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have hty : ty=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have htz : tz=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  cases hbx; cases hby; cases hbz; cases htx; cases hty; cases htz
  rfl

def initialBytes (byte : PhysicalByte) : SymbolicByte :=
  if h : byte.offset < 8 then
    if byte.allocation=1 then staleBytes ⟨byte.offset,h⟩
    else if byte.allocation=2 then integerBytes 8 (11 : BitVec 64) ⟨byte.offset,h⟩
    else inputBytes ⟨byte.offset,h⟩
  else .bits 0
def kernel (profile : MachineProfile) : KernelLaunch :=
  ⟨program,geometry,profile,memory,initialBytes⟩
def execution (profile : MachineProfile) : ExecutionCandidate (kernel profile) :=
  ⟨fun _ => oracle,fun _ => 4⟩
def rawEvents : List (Event SymbolicByte) :=
  afterStore.events++[⟨.program ⟨thread,4,0,0⟩,.threadExit⟩]

theorem actual_complete (profile : MachineProfile) : (execution profile).Complete := by
  intro t
  have ht := only_thread t
  subst t
  exact run_four_exits profile

theorem actual_thread_events (profile : MachineProfile) (t : ThreadCoord geometry) :
    (execution profile).threadEvents t=rawEvents := by
  have ht := only_thread t
  subst t
  exact run_four_events profile

theorem actual_execution_events (profile : MachineProfile) :
    (execution profile).events=rawEvents := by
  have ht : geometry.threadCoords=[coord] := rfl
  change geometry.threadCoords.flatMap (fun t : ThreadCoord geometry => (execution profile).threadEvents t)=_
  rw [ht]
  simp [actual_thread_events]

def outputSite (i : Fin 8) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 i.val⟩,⟨2,i.val⟩⟩
def inputSite (i : Fin 8) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 (16+i.val)⟩,⟨0,i.val⟩⟩
def observationSites : List GlobalObservationSite :=
  (List.finRange 8).map outputSite++(List.finRange 8).map inputSite

theorem output_site_resolves (i : Fin 8) :
    memory.layout (outputSite i).address=some (outputSite i).physical := by
  have hi := i.isLt
  have hm : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
  simp [memory,outputSite,BitVec.toNat_ofNat,hm,hi]

theorem input_site_resolves (i : Fin 8) :
    memory.layout (inputSite i).address=some (inputSite i).physical := by
  have hi := i.isLt
  have hm : (16+i.val)%18446744073709551616=16+i.val := Nat.mod_eq_of_lt (by omega)
  have hsmall : ¬16+i.val < 8 := by omega
  have hvalid : 16 ≤ 16+i.val ∧ 16+i.val < 24 := by omega
  simp [memory,inputSite,BitVec.toNat_ofNat,hm,hsmall,hvalid]

theorem observation_sites_unique : (observationSites.map GlobalObservationSite.physical).Nodup := by
  rw [observationSites,List.map_append,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.map_map]
    apply (List.nodup_finRange 8).map
    intro a b h
    apply Fin.ext
    exact congrArg PhysicalByte.offset h
  · rw [List.map_map]
    apply (List.nodup_finRange 8).map
    intro a b h
    apply Fin.ext
    exact congrArg PhysicalByte.offset h
  · intro byte hleft other hright hequal
    obtain ⟨site,hs,hpL⟩ := List.mem_map.mp hleft
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨site,hs,hpR⟩ := List.mem_map.mp hright
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    have h := congrArg PhysicalByte.allocation (hpL.trans (hequal.trans hpR.symm))
    change (2 : Nat)=0 at h
    cases h

def observationDomain : GlobalObservationDomain memory.layout :=
  { sites := observationSites
    global := by
      intro site hs
      rcases List.mem_append.mp hs with hs | hs
      all_goals obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      all_goals exact ⟨0,rfl⟩
    resolved := by
      intro site hs
      rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
        exact output_site_resolves i
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
        exact input_site_resolves i
    unique := observation_sites_unique
    covers := by
      intro device offset physical h
      cases device with
      | succ d => simp [memory] at h
      | zero =>
        rw [observationSites,List.map_append]
        by_cases hi : offset.toNat < 8
        · have heq : physical=⟨2,offset.toNat⟩ := by simpa [memory,hi] using h.symm
          subst physical
          apply List.mem_append_left
          rw [List.map_map]
          exact List.mem_map.mpr ⟨⟨offset.toNat,hi⟩,by simp,rfl⟩
        · have hvalid : 16 ≤ offset.toNat ∧ offset.toNat < 24 := by
            by_contra hn
            simp [memory,hi,hn] at h
          have heq : physical=⟨0,offset.toNat-16⟩ := by simpa [memory,hi,hvalid] using h.symm
          subst physical
          apply List.mem_append_right
          rw [List.map_map]
          exact List.mem_map.mpr ⟨⟨offset.toNat-16,by omega⟩,by simp,rfl⟩ }

def observedValues (byte : PhysicalByte) : SymbolicByte :=
  if h : byte.offset < 8 then
    if byte.allocation=2 then staleBytes ⟨byte.offset,h⟩ else initialBytes byte
  else initialBytes byte
def observedExecution (profile : MachineProfile) : ObservedExecution (kernel profile) :=
  ⟨execution profile,observationDomain,observedValues⟩
def prefixEvents : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++rawEvents++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]

theorem observed_events (profile : MachineProfile) :
    (observedExecution profile).events=prefixEvents++
      observationSites.map (fun site => observerEvent geometry.launch site (observedValues site.physical)) := by
  simp only [ObservedExecution.events,ObservedExecution.observerEvents,observedExecution]
  rw [actual_execution_events]
  rfl

noncomputable def shapeGraph (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  (observedExecution profile).toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)
noncomputable def readsFrom (profile : MachineProfile) (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop :=
  source=(if byte.allocation=2 then .event 6 else .initial) ∧ (shapeGraph profile).toByteGraph.readsByte read byte
noncomputable def coherence (profile : MachineProfile) (byte : PhysicalByte) (source target : WriteSource) : Prop :=
  source=.initial ∧ ∃ write written,target=.event write ∧ (shapeGraph profile).toByteGraph.writes write byte written
noncomputable def graph (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  (observedExecution profile).toGraph (readsFrom profile) (coherence profile) (fun _ _ => False)

#print axioms actual_complete
#print axioms observed_events


theorem prefix_inventory : prefixEvents=[
    ⟨.boundary geometry.launch,.boundary .kernelStart⟩,
    ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
    ⟨.program ⟨thread,1,0,0⟩,.asyncIssue ⟨⟨thread,1,0⟩,.group .copy⟩⟩,
    ⟨.asynchronous thread 1 0 0,
      .memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some sourceAccess,none⟩⟩,
    ⟨.asynchronous thread 1 0 1,
      .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩⟩,
    loadEvent,storeEvent,
    ⟨.program ⟨thread,4,0,0⟩,.threadExit⟩,
    ⟨.boundary geometry.launch,.boundary .kernelEnd⟩] := rfl

theorem prefix_length : prefixEvents.length=9 := rfl

theorem prefix_event (profile : MachineProfile) (id : Nat) (hi : id < 9) :
    (graph profile).event? id=prefixEvents[id]? := by
  change (observedExecution profile).events[id]?=_
  rw [observed_events]
  apply List.getElem?_append_left
  exact hi

theorem event_partition (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) :
    (id < 9 ∧ prefixEvents[id]?=some event) ∨
      (9 ≤ id ∧ ∃ site ∈ observationSites,
        event=observerEvent geometry.launch site (observedValues site.physical)) := by
  by_cases hi : id < 9
  · exact Or.inl ⟨hi,by rwa [prefix_event profile id hi] at he⟩
  · change (observedExecution profile).events[id]?=some event at he
    rw [observed_events,List.getElem?_append_right (by exact Nat.le_of_not_gt hi)] at he
    obtain ⟨site,hs,hsite⟩ := List.mem_map.mp (List.mem_of_getElem? he)
    exact Or.inr ⟨by omega,site,hs,hsite.symm⟩

theorem actual_memory_operations (profile : MachineProfile) (id : Nat)
    (operation : MemoryOperation SymbolicByte) (hm : (graph profile).memory? id=some operation) :
    (id=3 ∧ operation=⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some sourceAccess,none⟩) ∨
    (id=4 ∧ operation=⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩) ∨
    (id=5 ∧ operation=⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩) ∨
    (id=6 ∧ operation=⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some storeAccess⟩) ∨
    (∃ site ∈ observationSites,
      (graph profile).event? id=some (observerEvent geometry.launch site (observedValues site.physical)) ∧
      operation=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => observedValues site.physical⟩,none⟩) := by
  obtain ⟨event,he,hop⟩ : ∃ event,(graph profile).event? id=some event ∧ event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases event_partition profile id event he with ⟨hi,hprefix⟩ | ⟨_,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    (id=6 ∧ storeAccess.atPhysical memory.layout byte written) := by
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
    (id=5 ∧ loadAccess.atPhysical memory.layout byte readValue) ∨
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



theorem source_byte_resolves (i : Fin 8) :
    memory.layout (sourceAccess.footprint.byteAt i)=some ⟨0,i.val⟩ := by
  have h : ∀ i : Fin 8,memory.layout (sourceAccess.footprint.byteAt i)=some ⟨0,i.val⟩ := by decide
  exact h i

theorem shared_byte_resolves (i : Fin 8) :
    memory.layout (copyAccess.footprint.byteAt i)=some ⟨1,i.val⟩ := by
  have h : ∀ i : Fin 8,memory.layout (copyAccess.footprint.byteAt i)=some ⟨1,i.val⟩ := by decide
  exact h i

theorem output_byte_resolves (i : Fin 8) :
    memory.layout (storeAccess.footprint.byteAt i)=some ⟨2,i.val⟩ := by
  have h : ∀ i : Fin 8,memory.layout (storeAccess.footprint.byteAt i)=some ⟨2,i.val⟩ := by decide
  exact h i

theorem source_physical_index (byte : PhysicalByte) (value : SymbolicByte)
    (h : sourceAccess.atPhysical memory.layout byte value) :
    ∃ i : Fin 8,byte=⟨0,i.val⟩ ∧ value=inputBytes i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  rw [source_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩

theorem copy_physical_index (byte : PhysicalByte) (value : SymbolicByte)
    (h : copyAccess.atPhysical memory.layout byte value) :
    ∃ i : Fin 8,byte=⟨1,i.val⟩ ∧ value=inputBytes i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  rw [shared_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩

theorem load_physical_index (byte : PhysicalByte) (value : SymbolicByte)
    (h : loadAccess.atPhysical memory.layout byte value) :
    ∃ i : Fin 8,byte=⟨1,i.val⟩ ∧ value=staleBytes i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  change memory.layout (copyAccess.footprint.byteAt i)=some byte at hl
  rw [shared_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩

theorem store_physical_index (byte : PhysicalByte) (value : SymbolicByte)
    (h : storeAccess.atPhysical memory.layout byte value) :
    ∃ i : Fin 8,byte=⟨2,i.val⟩ ∧ value=staleBytes i := by
  obtain ⟨i,hl,hv⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  rw [output_byte_resolves i] at hl
  exact ⟨i,(Option.some.inj hl).symm,hv.symm⟩

theorem actual_write_location (profile : MachineProfile) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (graph profile).toByteGraph.writes id byte value) :
    (id=4 ∧ ∃ i : Fin 8,byte=⟨1,i.val⟩ ∧ value=inputBytes i) ∨
    (id=6 ∧ ∃ i : Fin 8,byte=⟨2,i.val⟩ ∧ value=staleBytes i) := by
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
    (graph profile).toByteGraph.writes 6 ⟨2,i.val⟩ (staleBytes i) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some storeAccess⟩,?_,
    storeAccess,rfl,storeAccess.footprint.byteAt i,MemoryAccess.atAddress_byteAt storeAccess i,output_byte_resolves i⟩
  change ((graph profile).event? 6).bind Event.memory?=_
  rw [prefix_event profile 6 (by decide)]
  rfl

theorem actual_copy_byte (profile : MachineProfile) (i : Fin 8) :
    (graph profile).toByteGraph.writes 4 ⟨1,i.val⟩ (inputBytes i) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩,?_,
    copyAccess,rfl,copyAccess.footprint.byteAt i,MemoryAccess.atAddress_byteAt copyAccess i,shared_byte_resolves i⟩
  change ((graph profile).event? 4).bind Event.memory?=_
  rw [prefix_event profile 4 (by decide)]
  rfl

theorem actual_load_byte (profile : MachineProfile) (i : Fin 8) :
    (graph profile).toByteGraph.reads 5 ⟨1,i.val⟩ (staleBytes i) := by
  refine ⟨⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩,?_,
    loadAccess,rfl,loadAccess.footprint.byteAt i,MemoryAccess.atAddress_byteAt loadAccess i,shared_byte_resolves i⟩
  change ((graph profile).event? 5).bind Event.memory?=_
  rw [prefix_event profile 5 (by decide)]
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
      (if byte.allocation=2 then .event 6 else .initial) value := by
  rcases actual_read_cases profile read byte value hr with ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨site,hs,he,hp⟩
  · obtain ⟨i,rfl,rfl⟩ := source_physical_index byte value hp
    change initialBytes ⟨0,i.val⟩=inputBytes i
    simp [initialBytes,i.isLt]
  · obtain ⟨i,rfl,rfl⟩ := load_physical_index byte value hp
    change initialBytes ⟨1,i.val⟩=staleBytes i
    simp [initialBytes,i.isLt]
  · obtain ⟨rfl,rfl⟩ := observer_physical_value site hs byte value hp
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      change (graph profile).toByteGraph.writes 6 ⟨2,i.val⟩ (observedValues ⟨2,i.val⟩)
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
  refine ⟨(if byte.allocation=2 then .event 6 else .initial),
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
  | .threadStart | .threadExit | .boundary _ | .asyncIssue _ | .memory _ => True
  | _ => False

theorem kind_inventory (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) : fixtureKind event.kind := by
  rcases event_partition profile id event he with ⟨hi,hp⟩ | ⟨_,site,_,rfl⟩
  · have hm := List.mem_of_getElem? hp
    rw [prefix_inventory] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals trivial
  · trivial

def ordinalShape (id : Nat) (event : Event SymbolicByte) : Prop :=
  match event.origin with
  | .observer _ _ => 9 ≤ id
  | .asynchronous _ _ _ _ => 3 ≤ id ∧ id ≤ 4
  | .program _ => match event.kind with
    | .threadStart => id=1
    | .threadExit => id=7
    | _ => True
  | .boundary _ => match event.kind with
    | .boundary .kernelStart => id=0
    | .boundary .kernelEnd => id=8
    | _ => False

theorem event_ordinals (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (graph profile).event? id=some event) : ordinalShape id event := by
  rcases event_partition profile id event he with ⟨hi,hp⟩ | ⟨hi,site,_,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hp
    all_goals cases hp
    all_goals norm_num [ordinalShape,loadEvent,storeEvent]
  · exact hi

theorem program_ordinals (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (hp : (graph profile).programPoint id=some point) :
    point.phase=0 ∧
      ((point.instruction=0 ∧ id=1) ∨ (point.instruction=1 ∧ id=2) ∨
       (point.instruction=2 ∧ id=5) ∨ (point.instruction=3 ∧ id=6) ∨
       (point.instruction=4 ∧ id=7)) := by
  obtain ⟨event,he,hp⟩ : ∃ event,(graph profile).event? id=some event ∧ event.programPoint=some point := by
    simpa only [ExecutionGraph.programPoint,Option.bind_eq_some_iff] using hp
  rcases event_partition profile id event he with ⟨hi,hraw⟩ | ⟨_,site,_,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [prefix_inventory,List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals cases hraw
    all_goals simp only [loadEvent,storeEvent,Event.programPoint,EventOrigin.programPoint] at hp
    all_goals cases hp
    all_goals simp
  · cases hp

theorem po_forward (profile : MachineProfile) (x y : Nat) (h : (graph profile).po x y) : x < y := by
  obtain ⟨p,q,hp,hq,hbefore⟩ := h
  obtain ⟨hpp,hp⟩ := program_ordinals profile x p hp
  obtain ⟨hqp,hq⟩ := program_ordinals profile y q hq
  have hi : p.instruction < q.instruction := by have hb:=hbefore.2; omega
  rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    rcases hq with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

theorem no_strong_write (profile : MachineProfile) (id : Nat) : ¬(graph profile).strongWrite id := by
  rintro ⟨event,he,operation,access,scope,hm,hw,hscope⟩
  have hop : (graph profile).memory? id=some operation := by
    simp [ExecutionGraph.memory?,he,hm]
  rcases actual_memory_operations profile id operation hop with ⟨_,rfl⟩ | ⟨_,rfl⟩ |
      ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨site,hs,he,rfl⟩
  all_goals cases hw
  all_goals cases hscope

theorem no_async_wait (profile : MachineProfile) (id : Nat) : (graph profile).asyncWait? id=none := by
  cases he : (graph profile).event? id with
  | none => simp [ExecutionGraph.asyncWait?,he]
  | some event =>
    have hk := kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.asyncWait?,fixtureKind]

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



theorem rf_event_store (profile : MachineProfile) (byte : PhysicalByte) (write read : Nat)
    (h : (graph profile).rf byte (.event write) read) : write=6 ∧ byte.allocation=2 := by
  by_cases hb : byte.allocation=2
  · have hw : write=6 := by simpa [graph,readsFrom,hb] using h.1
    exact ⟨hw,hb⟩
  · have hh:=h.1
    simp [hb] at hh

theorem rf_initial_not_output (profile : MachineProfile) (byte : PhysicalByte) (read : Nat)
    (h : (graph profile).rf byte .initial read) : byte.allocation ≠ 2 := by
  intro hb
  have hh := h.1
  simp [hb] at hh

theorem rf_event_forward (profile : MachineProfile) (byte : PhysicalByte) (write read : Nat)
    (h : (graph profile).rf byte (.event write) read) : write < read := by
  obtain ⟨rfl,hb⟩ := rf_event_store profile byte write read h
  obtain ⟨value,hr⟩ := h.2
  rcases actual_read_cases profile read byte value hr with ⟨_,hp⟩ | ⟨_,hp⟩ | ⟨site,hs,he,hp⟩
  · obtain ⟨i,hi,_⟩ := source_physical_index byte value hp
    have ha := congrArg PhysicalByte.allocation hi
    simp [hb] at ha
  · obtain ⟨i,hi,_⟩ := load_physical_index byte value hp
    have ha := congrArg PhysicalByte.allocation hi
    simp [hb] at ha
  · have ho := event_ordinals profile read _ he
    have hi : 9 ≤ read := by simpa [ordinalShape,observerEvent] using ho
    omega

theorem observation_source_is_store (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).toByteGraph.Observation (graph profile).po x y) : x=6 := by
  induction h with
  | direct _ hr =>
    obtain ⟨byte,hr⟩ := hr
    exact (rf_event_store profile byte _ _ hr).1
  | throughRMW _ _ _ ihFirst _ => exact ihFirst

theorem observation_forward (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).toByteGraph.Observation (graph profile).po x y) : x < y := by
  induction h with
  | direct _ hr =>
    obtain ⟨byte,hr⟩ := hr
    exact rf_event_forward profile byte _ _ hr
  | throughRMW _ _ _ ihFirst ihLast => exact Nat.lt_trans ihFirst ihLast

theorem rf_same_store_source (profile : MachineProfile) (read write : Nat)
    (byte other : PhysicalByte) (value : SymbolicByte)
    (h : (graph profile).rf byte (.event write) read)
    (hw : (graph profile).toByteGraph.writes write other value) :
    (if other.allocation=2 then .event 6 else .initial : WriteSource)=.event write := by
  obtain ⟨rfl,_⟩ := rf_event_store profile byte write read h
  rcases actual_write_location profile 6 other value hw with ⟨hi,_⟩ | ⟨_,i,hi,_⟩
  · omega
  · have ha := congrArg PhysicalByte.allocation hi
    change other.allocation=2 at ha
    simp [ha]

theorem single_copy (profile : MachineProfile) :
    (graph profile).toByteGraph.SingleCopyAtomicity (graph profile).po := by
  intro read write byte other source _ _ ⟨value,hw⟩ hrf hco hother
  have hs : source=.initial := hco.1
  subst source
  have hsource := rf_same_store_source profile read write byte other value hrf hw
  have hinit := hother.1
  rw [hsource] at hinit
  cases hinit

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

#print axioms single_copy
#print axioms observation_source_is_store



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

theorem completion_late (profile : MachineProfile) (x y : Nat)
    (h : (graph profile).completionSW x y) (hxcut : x=4 ∨ 8 ≤ x) : 8 ≤ y := by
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
    · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      have hb : 9 ≤ x := by simpa [ordinalShape,observerEvent] using ho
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

theorem copy_order_cases (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (x y : Nat) (h : (graph profile).copyAwareOrder barriers matching x y) :
    (graph profile).completionSW x y ∨ (x=2 ∧ (y=3 ∨ y=4)) ∨ (x=3 ∧ y=4) := by
  rcases h with hordinary | hrelease | hmbarrier | hissue | hcopy | hgroup
  · exact Or.inl (ordinary_sw_is_completion profile barriers x y hordinary)
  · obtain ⟨write,read,hr,_⟩ := hrelease
    rcases hr with hr | hr
    · exact False.elim (no_release_pattern profile x write hr)
    · exact False.elim (no_async_release_pattern profile x write hr)
  · obtain ⟨object,ai,wi,ar,wr,wait,state,_,_,_,hr,_⟩ := hmbarrier
    rw [no_mbarrier] at hr
    cases hr
  · exact Or.inr (Or.inl (async_issue_cases profile x y hissue))
  · exact Or.inr (Or.inr (copy_read_write_cases profile x y hcopy))
  · obtain ⟨_,point,waitRecord,operation,_,_,hw,_⟩ := hgroup
    rw [no_async_wait] at hw
    cases hw

theorem copy_order_forward (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (x y : Nat) (h : (graph profile).copyAwareOrder barriers matching x y) : x < y := by
  rcases copy_order_cases profile barriers matching x y h with h | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩
  · exact completion_forward profile x y h
  all_goals decide

theorem copy_order_late (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (x y : Nat) (h : (graph profile).copyAwareOrder barriers matching x y)
    (hx : x=4 ∨ 8 ≤ x) : 8 ≤ y := by
  rcases copy_order_cases profile barriers matching x y h with h | ⟨h,_⟩ | ⟨h,_⟩
  · exact completion_late profile x y h hx
  all_goals omega

theorem po_not_late (profile : MachineProfile) (x y : Nat) (hx : x=4 ∨ 8 ≤ x) :
    ¬(graph profile).po x y := by
  rintro ⟨p,q,hp,hq,hbefore⟩
  obtain ⟨_,hp⟩ := program_ordinals profile x p hp
  rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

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

theorem copy_base_late (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (x y : Nat) (h : (graph profile).copyAwareBaseCausality barriers matching x y)
    (hx : x=4 ∨ 8 ≤ x) : 8 ≤ y := by
  have hn : ∀ a b,(graph profile).copyAwareBaseCausality barriers matching a b →
      (a=4 ∨ 8 ≤ a) → 8 ≤ b := by
    intro a b hp
    induction hp with
    | edge he =>
      intro ha
      rcases he with hpo | hcopy
      · exact False.elim (po_not_late profile _ _ ha hpo)
      · exact copy_order_late profile barriers matching _ _ hcopy ha
    | tail _ he ih =>
      intro ha
      have hm := ih ha
      rcases he with hpo | hcopy
      · exact False.elim (po_not_late profile _ _ (Or.inr hm) hpo)
      · exact copy_order_late profile barriers matching _ _ hcopy (Or.inr hm)
  exact hn x y h hx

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

theorem base_late (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (x y : Nat) (h : (graph profile).wgmmaAwareBaseCausality barriers matching x y)
    (hx : x=4 ∨ 8 ≤ x) : 8 ≤ y := by
  have hn : ∀ a b,(graph profile).wgmmaAwareBaseCausality barriers matching a b →
      (a=4 ∨ 8 ≤ a) → 8 ≤ b := by
    intro a b hp
    induction hp with
    | edge he =>
      intro ha
      rcases he with hcopy | hfence
      · exact copy_base_late profile barriers matching _ _ hcopy ha
      · exact False.elim (no_wgmma_proxy_order profile _ _ hfence)
    | tail _ he ih =>
      intro ha
      have hm := ih ha
      rcases he with hcopy | hfence
      · exact copy_base_late profile barriers matching _ _ hcopy (Or.inr hm)
      · exact False.elim (no_wgmma_proxy_order profile _ _ hfence)
  exact hn x y h hx

#print axioms base_forward
#print axioms base_late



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

theorem proxy_base_from_copy_late (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (y : Nat)
    (h : (graph profile).proxyPreservedBaseFor
      ((graph profile).wgmmaAwareBaseCausality barriers matching) byte 4 y) : 8 ≤ y := by
  rcases h with (hbidirectional | hdirectional) | hcompletion
  · obtain ⟨ax,ay,px,py,_,_,_,_,hpath⟩ := hbidirectional
    rcases hpath with ⟨_,_,_,hb⟩ | ⟨_,_,_,hb⟩ |
      ⟨_,fence,hbridge,_⟩ | ⟨_,fence,hbridge,_⟩ | ⟨fence,last,hbridge,_⟩
    · exact base_late profile barriers matching 4 y hb (Or.inl rfl)
    · exact base_late profile barriers matching 4 y hb (Or.inl rfl)
    · exact False.elim (no_source_bridge profile _ byte 4 fence px hbridge)
    · exact False.elim (no_destination_bridge profile _ byte fence y py hbridge)
    · exact False.elim (no_source_bridge profile _ byte 4 fence px hbridge)
  · obtain ⟨ax,ay,release,acquire,_,_,_,_,hf,_⟩ := hdirectional
    exact False.elim (no_directional_fences profile release acquire ax ay hf)
  · obtain ⟨ax,ay,px,py,first,finish,_,_,_,_,_,hbefore,hcomp,hafter⟩ := hcompletion
    have hcut : first=4 ∨ 8 ≤ first := by
      rcases hbefore with h | h
      · exact Or.inl h.symm
      · exact Or.inr (base_late profile barriers matching 4 first h (Or.inl rfl))
    have hmiddle := completion_late profile first finish hcomp hcut
    have hright : finish ≤ y := by
      rcases hafter with h | h
      · omega
      · exact Nat.le_of_lt (base_forward profile barriers matching finish y h)
    omega

theorem cause_forward (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (graph profile).wgmmaAwareCause barriers matching byte x y) : x < y := by
  have hbase := ((graph profile).wgmmaAwareCause_iff_without_completions
    barriers matching (no_mbarrier profile) (no_async_wait profile) byte x y).mp h
  rcases hbase with h | ⟨middle,ho,h⟩
  · exact proxy_base_forward profile barriers matching byte x y h
  · exact Nat.lt_trans (observation_forward profile x middle ho)
      (proxy_base_forward profile barriers matching byte middle y h)

theorem no_copy_to_load_cause (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) : ¬(graph profile).wgmmaAwareCause barriers matching byte 4 5 := by
  intro h
  have hbase := ((graph profile).wgmmaAwareCause_iff_without_completions
    barriers matching (no_mbarrier profile) (no_async_wait profile) byte 4 5).mp h
  rcases hbase with h | ⟨middle,ho,h⟩
  · have hn := proxy_base_from_copy_late profile barriers matching byte 5 h
    omega
  · have hn := observation_source_is_store profile 4 middle ho
    omega

#print axioms cause_forward
#print axioms no_copy_to_load_cause



theorem observer_allocation (site : GlobalObservationSite) (hs : site ∈ observationSites) :
    site.physical.allocation=0 ∨ site.physical.allocation=2 := by
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact Or.inr rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact Or.inl rfl

theorem shared_read_id (profile : MachineProfile) (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (hr : (graph profile).toByteGraph.reads read byte value) (hb : byte.allocation=1) : read=5 := by
  rcases actual_read_cases profile read byte value hr with ⟨_,hp⟩ | ⟨hid,_⟩ | ⟨site,hs,he,hp⟩
  · obtain ⟨i,hi,_⟩ := source_physical_index byte value hp
    have ha := congrArg PhysicalByte.allocation hi
    simp [hb] at ha
  · exact hid
  · have heq := (observer_physical_value site hs byte value hp).1
    have ha := congrArg PhysicalByte.allocation heq
    have hg := observer_allocation site hs
    omega

theorem copy_not_in_po (profile : MachineProfile) :
    (∀ other,¬(graph profile).po 4 other) ∧ (∀ other,¬(graph profile).po other 4) := by
  have he : (graph profile).event? 4=some
      ⟨.asynchronous thread 1 0 1,
        .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩⟩ := by
    rw [prefix_event profile 4 (by decide)]
    rfl
  exact (graph profile).async_not_in_po 4 _ thread 1 0 1 he rfl

theorem copy_memory (profile : MachineProfile) :
    (graph profile).memory? 4=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩ := by
  unfold ExecutionGraph.memory?
  rw [prefix_event profile 4 (by decide)]
  rfl

theorem shared_load_copy_not_strong (profile : MachineProfile) :
    ¬(graph profile).toByteGraph.strong (graph profile).po 5 4 := by
  rintro ⟨m,n,hm,hn,hstrong⟩
  change (graph profile).memory? 4=some n at hn
  rw [copy_memory] at hn
  cases hn
  rcases hstrong.1 with hpo | hpo | ⟨sx,sy,hsx,hsy,_⟩
  · exact (copy_not_in_po profile).2 5 hpo
  · exact (copy_not_in_po profile).1 5 hpo
  · cases hsy

theorem from_read_cases (profile : MachineProfile) (byte : PhysicalByte) (read write : Nat)
    (h : (graph profile).toByteGraph.fr byte read write) : read=5 ∧ write=4 := by
  obtain ⟨source,hrf,hco⟩ := h
  obtain ⟨rfl,write',written,heq,hw⟩ := hco
  cases heq
  have hnot := rf_initial_not_output profile byte read hrf
  rcases actual_write_location profile write byte written hw with ⟨rfl,i,hi,_⟩ | ⟨_,i,hi,_⟩
  · have ha : byte.allocation=1 := congrArg PhysicalByte.allocation hi
    obtain ⟨value,hr⟩ := hrf.2
    exact ⟨shared_read_id profile read byte value hr ha,rfl⟩
  · have ha : byte.allocation=2 := congrArg PhysicalByte.allocation hi
    exact False.elim (hnot ha)

theorem strong_communication_forward (profile : MachineProfile) (x y : Nat)
    (hs : (graph profile).toByteGraph.strong (graph profile).po x y)
    (h : (graph profile).toByteGraph.communication x y) : x < y := by
  rcases h with ⟨byte,hrf | hco | hfr⟩
  · exact rf_event_forward profile byte x y hrf
  · cases hco.1
  · obtain ⟨rfl,rfl⟩ := from_read_cases profile byte x y hfr.2
    exact False.elim (shared_load_copy_not_strong profile hs)

theorem sc_per_location (profile : MachineProfile) :
    (graph profile).toByteGraph.SCPerLocation (graph profile).po := by
  intro slice _ id hpath
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r := fun x y : Nat => x < y) (fun {_ _ _} a b => Nat.lt_trans a b)
  apply Rel.tc_mono (s := fun x y : Nat => x < y) _ hpath
  rintro x y ⟨_,hpo | ⟨hs,hcomm⟩,_⟩
  · exact po_forward profile x y hpo
  · exact strong_communication_forward profile x y hs hcomm

theorem coherence_axiom (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.CoherenceAxiom ((graph profile).wgmmaAwareCause barriers matching) := by
  intro x y byte a b hx hy hc
  have heq := writes_unique_per_byte profile x y byte a b hx hy
  subst y
  exact False.elim (Nat.lt_irrefl x (cause_forward profile barriers matching byte x x hc))

theorem causality_read_before_write (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.CausalityReadBeforeWrite ((graph profile).wgmmaAwareCause barriers matching) := by
  intro read write byte _ _ hc hrf
  have hforward := rf_event_forward profile byte write read hrf
  have hbackward := cause_forward profile barriers matching byte read write hc
  omega

theorem causality_write_before_read (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.CausalityWriteBeforeRead ((graph profile).wgmmaAwareCause barriers matching) := by
  intro write read byte source written hw ⟨value,hr⟩ hc hco hrf
  have hs : source=.initial := hco.1
  subst source
  have hnot := rf_initial_not_output profile byte read hrf
  rcases actual_write_location profile write byte written hw with ⟨rfl,i,hi,_⟩ | ⟨_,i,hi,_⟩
  · have ha : byte.allocation=1 := congrArg PhysicalByte.allocation hi
    have hid := shared_read_id profile read byte value hr ha
    subst read
    exact no_copy_to_load_cause profile barriers matching byte hc
  · have ha : byte.allocation=2 := congrArg PhysicalByte.allocation hi
    exact hnot ha

theorem constructed_memory_axioms (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph profile).toByteGraph.MemoryAxioms (graph profile).po
      ((graph profile).wgmmaAwareCause barriers matching) := by
  intro _
  exact ⟨read_source_law profile _ _,value_agreement profile _ _,coherence_structure profile,
    coherence_comparability profile,coherence_races profile _,coherence_axiom profile barriers matching,
    single_copy profile,rmw_atomicity profile,sc_per_location profile,
    causality_read_before_write profile barriers matching,causality_write_before_read profile barriers matching⟩

#print axioms sc_per_location
#print axioms constructed_memory_axioms



theorem store_memory (profile : MachineProfile) :
    (graph profile).memory? 6=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some storeAccess⟩ := by
  unfold ExecutionGraph.memory?
  rw [prefix_event profile 6 (by decide)]
  rfl

theorem exit_event (profile : MachineProfile) :
    (graph profile).event? 7=some ⟨.program ⟨thread,4,0,0⟩,.threadExit⟩ := by
  rw [prefix_event profile 7 (by decide)]
  rfl

theorem end_event (profile : MachineProfile) :
    (graph profile).event? 8=some ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ := by
  rw [prefix_event profile 8 (by decide)]
  rfl

theorem store_to_observer (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (id : Nat) (site : GlobalObservationSite) (hs : site ∈ observationSites)
    (he : (graph profile).event? id=some (observerEvent geometry.launch site (observedValues site.physical)))
    (byte : PhysicalByte) (written : SymbolicByte)
    (hw : storeAccess.atPhysical memory.layout byte written) (hsite : byte=site.physical) :
    (graph profile).wgmmaAwareCause barriers matching byte 6 id := by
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
  have hstoreAddress : g.accessesAddress 6 address byte :=
    ⟨hl,_,storeAccess,hm,Or.inr rfl,hc⟩
  have hreadAddress : g.accessesAddress id site.address byte :=
    ⟨hsiteLayout,_,⟨singletonFootprint site.address,fun _ => observedValues site.physical⟩,
      hr,Or.inl rfl,hcontains⟩
  have hpo : g.po 6 7 := by
    refine ⟨⟨thread,3,0,0⟩,⟨thread,4,0,0⟩,?_,?_,rfl,by decide⟩
    · unfold ExecutionGraph.programPoint
      rw [prefix_event profile 6 (by decide)]
      rfl
    · simp [ExecutionGraph.programPoint,g,exit_event,Event.programPoint,EventOrigin.programPoint]
  have hfinish : g.completionSW 7 8 :=
    Or.inl ⟨_,_,⟨thread,4,0,0⟩,geometry.launch,exit_event profile,end_event profile,rfl,rfl,rfl,rfl,rfl⟩
  have hobserve : g.completionSW 8 id :=
    Or.inr (Or.inl ⟨_,_,geometry.launch,site.address,end_event profile,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have hord := g.completion_cause_from_exit barriers byte 6 7 8 id address site.address .generic .generic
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
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem observed_output_is_stale (profile : MachineProfile) (i : Fin 8) :
    (observedExecution profile).observe ⟨2,i.val⟩=staleBytes i := by
  rw [(observedExecution profile).observe_allocated 0 (BitVec.ofNat 64 i.val) ⟨2,i.val⟩
    (output_site_resolves i)]
  simp [observedExecution,observedValues,i.isLt]

theorem stale_output_nonzero : staleBytes ⟨0,by decide⟩ ≠ inputBytes ⟨0,by decide⟩ := by
  simp [staleBytes,inputBytes,integerBytes,bitBytes,staleValue]

theorem complete_component_stale_output_exists (profile : MachineProfile) :
    ∃ e : ObservedExecution (kernel profile),
      e.execution.Complete ∧ ComponentConsistent e ∧
      (graph profile).toByteGraph.noMixedSizeRace (graph profile).po
        ((graph profile).wgmmaAwareCause (witness profile).barriers emptyMatching) ∧
      ∀ i : Fin 8,e.observe ⟨2,i.val⟩=staleBytes i :=
  ⟨observedExecution profile,actual_complete profile,
    ⟨witness profile,all_candidate_constraints profile⟩,
    no_mixed_size_race profile (witness profile).barriers emptyMatching,
    observed_output_is_stale profile⟩

#print axioms all_candidate_constraints
#print axioms complete_component_stale_output_exists



theorem load_memory (profile : MachineProfile) :
    (graph profile).memory? 5=some
      ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some loadAccess,none⟩ := by
  unfold ExecutionGraph.memory?
  rw [prefix_event profile 5 (by decide)]
  rfl

theorem copy_load_not_strong (profile : MachineProfile) :
    ¬(graph profile).toByteGraph.strong (graph profile).po 4 5 := by
  rintro ⟨m,n,hm,hn,hstrong⟩
  change (graph profile).memory? 4=some m at hm
  rw [copy_memory] at hm
  cases hm
  rcases hstrong.1 with hpo | hpo | ⟨sx,sy,hsx,hsy,_⟩
  · exact (copy_not_in_po profile).1 5 hpo
  · exact (copy_not_in_po profile).2 5 hpo
  · cases hsx

theorem actual_copy_load_race (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (i : Fin 8) :
    (graph profile).toByteGraph.raceAt (graph profile).po
      ((graph profile).wgmmaAwareCause barriers matching) ⟨1,i.val⟩ 4 5 := by
  have hoverlap : (graph profile).toByteGraph.virtualOverlap 4 5 :=
    ⟨_,_,copyAccess,loadAccess,copy_memory profile,load_memory profile,Or.inr rfl,Or.inl rfl,
      ⟨⟨.shared thread.cta,0⟩,by decide,by decide⟩⟩
  refine ⟨⟨by decide,hoverlap,Or.inl ⟨⟨inputBytes i,actual_copy_byte profile i⟩,
    Or.inl ⟨staleBytes i,actual_load_byte profile i⟩⟩⟩,
    no_copy_to_load_cause profile barriers matching _,?_,copy_load_not_strong profile⟩
  intro h
  have hf := cause_forward profile barriers matching ⟨1,i.val⟩ 5 4 h
  omega

theorem actual_load_copy_race (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (i : Fin 8) :
    (graph profile).toByteGraph.raceAt (graph profile).po
      ((graph profile).wgmmaAwareCause barriers matching) ⟨1,i.val⟩ 5 4 := by
  have hoverlap : (graph profile).toByteGraph.virtualOverlap 5 4 :=
    ⟨_,_,loadAccess,copyAccess,load_memory profile,copy_memory profile,Or.inl rfl,Or.inr rfl,
      ⟨⟨.shared thread.cta,0⟩,by decide,by decide⟩⟩
  refine ⟨⟨by decide,hoverlap,Or.inr ⟨⟨staleBytes i,actual_load_byte profile i⟩,
    ⟨inputBytes i,actual_copy_byte profile i⟩⟩⟩,
    ?_,no_copy_to_load_cause profile barriers matching _,shared_load_copy_not_strong profile⟩
  intro h
  have hf := cause_forward profile barriers matching ⟨1,i.val⟩ 5 4 h
  omega

theorem actual_load_tainted (profile : MachineProfile) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (i : Fin 8) :
    (graph profile).toByteGraph.tainted (graph profile).po
      ((graph profile).wgmmaAwareCause barriers matching) 5 ⟨1,i.val⟩ := by
  have hrace : (graph profile).toByteGraph.dataRace (graph profile).po
      ((graph profile).wgmmaAwareCause barriers matching) 5 4 :=
    ⟨⟨1,i.val⟩,actual_load_copy_race profile barriers matching i⟩
  exact Or.inl ⟨4,inputBytes i,actual_copy_byte profile i,hrace,
    no_mixed_size_race profile barriers matching 5 4 hrace⟩

theorem initial_input_byte (i : Fin 8) : initialBytes ⟨0,i.val⟩=inputBytes i := by
  simp [initialBytes,i.isLt]

theorem initial_shared_byte (i : Fin 8) : initialBytes ⟨1,i.val⟩=staleBytes i := by
  simp [initialBytes,i.isLt]

/-- One and the same actual complete graph, relation/matching witness,
no-mixed-race proof and nonzero stale output. It is accepted by the current
component assembly; it is not a full ISA/UB or hardware execution claim. -/
theorem complete_joint_uniform_race_stale_output_exists (profile : MachineProfile) :
    ∃ (e : ObservedExecution (kernel profile)) (w : ConsistencyWitness),
      e.execution.Complete ∧ CandidateConstraints e w ∧
      (w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e) ∧
      (w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) 4 5 ∧
      (∀ i : Fin 8,e.observe ⟨2,i.val⟩=staleBytes i) ∧
      e.observe ⟨2,0⟩ ≠ inputBytes ⟨0,by decide⟩ := by
  refine ⟨observedExecution profile,witness profile,actual_complete profile,all_candidate_constraints profile,
    no_mixed_size_race profile (witness profile).barriers emptyMatching,
    ⟨⟨1,0⟩,actual_copy_load_race profile (witness profile).barriers emptyMatching ⟨0,by decide⟩⟩,
    observed_output_is_stale profile,?_⟩
  rw [observed_output_is_stale profile ⟨0,by decide⟩]
  exact stale_output_nonzero

#print axioms actual_load_tainted
#print axioms complete_joint_uniform_race_stale_output_exists

end PTX.Tests.CpAsyncWeakExecution
