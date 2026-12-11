import Common.Proof
import Tests.Execution.CpAsyncWeak
import Common.Proof.Execution.State.CopyMBarrierDataRules

namespace PTX.Tests.CpAsyncMBarrierExecution
open PTX.Model
open PTX.Tests.CpAsyncWeakExecution

def memory : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun a =>
    match a.space with
    | .global 0 =>
      if a.offset.toNat < 8 then some ⟨2,a.offset.toNat⟩
      else if 16 ≤ a.offset.toNat ∧ a.offset.toNat < 24 then some ⟨0,a.offset.toNat-16⟩ else none
    | .shared owner => if owner=thread.cta ∧ a.offset.toNat < 16 then some ⟨1,a.offset.toNat⟩ else none
    | _ => none,fun _ => none⟩
def barrierAddress : ByteAddress := ⟨.shared thread.cta,8⟩
def barrierAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,8,8,by decide,by decide⟩,fun _ => .bits 0⟩
def pointer : MemoryOperand := ⟨.immediate (.bits 64 8),0⟩
def initializeSpec : MBarrierInstruction :=
  ⟨.sharedCTA,pointer,.relaxed,.cta,.initialize .v0 (.immediate (.bits 32 1))⟩
def trackingSpec (noIncrement : Bool) : CopyMBarrierInstruction :=
  ⟨.sharedCTA,pointer,noIncrement⟩
def waitSpec (sem : MemorySemantics) : MBarrierInstruction :=
  ⟨.sharedCTA,pointer,sem,.cta,
    .wait .primary true (.immediate (.bits 32 0)) 1 none true none⟩
def freshValue : BitVec 64 := 0
def oracle : Oracle := fun q =>
  if q=0 then .bytes 8 inputBytes
  else if q=1 then .scalar (.predicate true) else .scalar (.bits 64 freshValue)

theorem source_valid :
    MachineState.makeMemoryAccess memory thread .global 16 ⟨8,by decide,inputBytes⟩ 8=.ok sourceAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 16 _ 8 ⟨.global 0,16⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)
theorem destination_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0 ⟨8,by decide,inputBytes⟩ 8=.ok copyAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)
theorem barrier_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 8 ⟨8,by decide,fun _ => .bits 0⟩=.ok barrierAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 8 _ 8 barrierAddress
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

def controlEvent (instruction : Nat) (sem : MemorySemantics) (op : MBarrierOperation) : Event SymbolicByte :=
  ⟨.program ⟨thread,instruction,0,0⟩,.mbarrier ⟨barrierAddress,sem,.cta,op⟩⟩
def afterInit : MachineState :=
  {state with events := state.events++[controlEvent 1 .relaxed (.initialize .v0 1)]}.advance
def afterCopy : MachineState :=
  { afterInit with
    query := 1
    events := afterInit.events++
    cpAsyncEvents thread 2 (some sourceAccess) copyAccess}.advance
def afterTracking (noIncrement : Bool) : MachineState :=
  {afterCopy with events := afterCopy.events++
    MachineState.copyMBarrierControlEvents thread 3 barrierAddress noIncrement}.advance
def waiting : MBarrierWaitRecord := ⟨.primary,.parity 0,true,none⟩
def afterWait (sem : MemorySemantics) : MachineState :=
  ({afterTracking true with query := 2,events := (afterTracking true).events++
    [controlEvent 4 sem (.wait waiting)]}.advance).write 1 (.predicate true)

theorem actual_initialize :
    state.evalMBarrier geometry coord memory oracle initializeSpec=.ok afterInit := by
  have hb := barrier_valid
  dsimp [thread] at hb
  simp [MachineState.evalMBarrier,initializeSpec,pointer,
    MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
    MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
    MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
    MachineState.pointerBits,MachineState.uint32Operand,MachineState.bits,
    afterInit,controlEvent,barrierAddress,state,MachineState.initial,barrierAccess,hb,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_copy : afterInit.evalCpAsync geometry coord memory oracle copySpec=.ok afterCopy := by
  have hp : paddedBytes inputBytes 8=inputBytes := by funext i; simp [paddedBytes]
  apply MachineState.evalCpAsync_nonempty (ordinary := by rfl) afterInit geometry coord memory oracle copySpec 16 0 8 (by decide)
    ⟨8,by decide,inputBytes⟩ sourceAccess copyAccess
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · rfl
  · exact source_valid
  · change MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨8,by decide,paddedBytes inputBytes 8⟩ 8=.ok copyAccess
    rw [hp]
    exact destination_valid

theorem actual_tracking (noIncrement : Bool) :
    afterCopy.evalCopyMBarrier geometry coord memory (trackingSpec noIncrement)=
      .ok (afterTracking noIncrement) := by
  have hb := barrier_valid
  dsimp [thread] at hb
  simp [MachineState.evalCopyMBarrier,trackingSpec,pointer,
    MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MBarrierInstruction.targetOwnerValid,afterCopy,afterInit,state,
    MachineState.initial,MachineState.advance,barrierAccess,hb,afterTracking,
    MachineState.copyMBarrierControlEvents,barrierAddress,thread,List.append_assoc,pure,bind,Except.bind,Except.pure]

theorem actual_wait_acquire :
    (afterTracking true).evalMBarrier geometry coord memory oracle (waitSpec .acquire)=
      .ok (afterWait .acquire) := by
  have hb := barrier_valid
  dsimp [thread] at hb
  simp [MachineState.evalMBarrier,waitSpec,pointer,
    MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
    MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
    MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
    MachineState.pointerBits,MachineState.uint32Operand,MachineState.bits,
    afterWait,controlEvent,barrierAddress,afterTracking,afterCopy,afterInit,state,MachineState.initial,
    MachineState.advance,barrierAccess,hb,MachineState.write,MachineState.readOracle,
    oracle,waiting,Except.mapError,pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_wait_relaxed :
    (afterTracking true).evalMBarrier geometry coord memory oracle (waitSpec .relaxed)=
      .ok (afterWait .relaxed) := by
  have hb := barrier_valid
  dsimp [thread] at hb
  simp [MachineState.evalMBarrier,waitSpec,pointer,
    MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
    MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
    MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
    MachineState.pointerBits,MachineState.uint32Operand,MachineState.bits,
    afterWait,controlEvent,barrierAddress,afterTracking,afterCopy,afterInit,state,MachineState.initial,
    MachineState.advance,barrierAccess,hb,MachineState.write,MachineState.readOracle,
    oracle,waiting,Except.mapError,pure,bind,Except.bind,Except.pure]
  rfl

#print axioms actual_initialize
#print axioms actual_copy
#print axioms actual_tracking
#print axioms actual_wait_acquire
#print axioms actual_wait_relaxed

def loadEvent : Event SymbolicByte :=
  ⟨.program ⟨thread,5,0,0⟩,.memory
    ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some copyAccess,none⟩⟩
def afterLoad (sem : MemorySemantics) : MachineState :=
  ({afterWait sem with query := 3,events := (afterWait sem).events++[loadEvent]}.advance).write 0 (.bits 64 freshValue)
def afterExit (sem : MemorySemantics) : MachineState :=
  { (afterLoad sem).advance with
    status := .exited
    events := (afterLoad sem).events++[⟨.program ⟨thread,6,0,0⟩,.threadExit⟩] }

theorem actual_load (sem : MemorySemantics) :
    (afterWait sem).evalLoad geometry coord memory oracle loadSpec=.ok (afterLoad sem) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 freshValue)=some ⟨8,by decide,inputBytes⟩ := rfl
  have ha := destination_valid
  dsimp [thread] at ha
  simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.readOracle,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
    he,IntegerWidth.bits,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,afterWait,afterTracking,afterCopy,afterInit,state,
    MachineState.initial,MachineState.advance,oracle,copyAccess,ha,afterLoad,loadEvent,
    MachineState.emitMemory,MachineState.write,Except.mapError,pure,bind,Except.bind,Except.pure]
  rfl

def program (sem : MemorySemantics) : List Instruction :=
  [⟨none,.mbarrier initializeSpec⟩,⟨none,.cpAsync copySpec⟩,
    ⟨none,.copyMBarrier (trackingSpec true)⟩,⟨none,.mbarrier (waitSpec sem)⟩,
    ⟨none,.load loadSpec⟩,⟨none,.scalar .exit⟩]

theorem run_initialize (profile : MachineProfile) (sem : MemorySemantics) :
    MachineState.run (program sem) geometry coord profile memory oracle 1=afterInit := by
  change state.step geometry coord profile memory oracle ⟨none,.mbarrier initializeSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_initialize]
  rfl
theorem run_copy (profile : MachineProfile) (sem : MemorySemantics) :
    MachineState.run (program sem) geometry coord profile memory oracle 2=afterCopy := by
  change MachineState.tick (program sem) geometry coord profile memory oracle
    (MachineState.run (program sem) geometry coord profile memory oracle 1)=_
  rw [run_initialize]
  change afterInit.step geometry coord profile memory oracle ⟨none,.cpAsync copySpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_copy]
  rfl
theorem run_tracking (profile : MachineProfile) (sem : MemorySemantics) :
    MachineState.run (program sem) geometry coord profile memory oracle 3=afterTracking true := by
  change MachineState.tick (program sem) geometry coord profile memory oracle
    (MachineState.run (program sem) geometry coord profile memory oracle 2)=_
  rw [run_copy]
  change afterCopy.step geometry coord profile memory oracle ⟨none,.copyMBarrier (trackingSpec true)⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_tracking]
  rfl
theorem run_wait (profile : MachineProfile) (sem : MemorySemantics)
    (hsem : sem=.acquire ∨ sem=.relaxed) :
    MachineState.run (program sem) geometry coord profile memory oracle 4=afterWait sem := by
  change MachineState.tick (program sem) geometry coord profile memory oracle
    (MachineState.run (program sem) geometry coord profile memory oracle 3)=_
  rw [run_tracking]
  change (afterTracking true).step geometry coord profile memory oracle ⟨none,.mbarrier (waitSpec sem)⟩=_
  rcases hsem with rfl | rfl
  · simp only [MachineState.step,MachineState.evalOpcode,actual_wait_acquire];rfl
  · simp only [MachineState.step,MachineState.evalOpcode,actual_wait_relaxed];rfl
theorem run_load (profile : MachineProfile) (sem : MemorySemantics)
    (hsem : sem=.acquire ∨ sem=.relaxed) :
    MachineState.run (program sem) geometry coord profile memory oracle 5=afterLoad sem := by
  change MachineState.tick (program sem) geometry coord profile memory oracle
    (MachineState.run (program sem) geometry coord profile memory oracle 4)=_
  rw [run_wait profile sem hsem]
  change (afterWait sem).step geometry coord profile memory oracle ⟨none,.load loadSpec⟩=_
  simp only [MachineState.step,MachineState.evalOpcode,actual_load];rfl
theorem run_exit (profile : MachineProfile) (sem : MemorySemantics)
    (hsem : sem=.acquire ∨ sem=.relaxed) :
    MachineState.run (program sem) geometry coord profile memory oracle 6=afterExit sem := by
  change MachineState.tick (program sem) geometry coord profile memory oracle
    (MachineState.run (program sem) geometry coord profile memory oracle 5)=_
  rw [run_load profile sem hsem]
  rfl

noncomputable def graph (sem : MemorySemantics) : ExecutionGraph SymbolicByte :=
  ⟨(afterExit sem).events,memory.layout,initialBytes,
    (fun _ _ _ => False),(fun _ _ _ => False),(fun _ _ => False),none⟩

theorem event_inventory (sem : MemorySemantics) : (graph sem).events=[
    ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
    controlEvent 1 .relaxed (.initialize .v0 1),
    ⟨.program ⟨thread,2,0,0⟩,.asyncIssue ⟨⟨thread,2,0⟩,.group .copy⟩⟩,
    ⟨.asynchronous thread 2 0 0,
      .memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some sourceAccess,none⟩⟩,
    ⟨.asynchronous thread 2 0 1,
      .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩⟩,
    ⟨.program ⟨thread,3,0,0⟩,.asyncIssue ⟨⟨thread,3,0⟩,.copyMBarrier barrierAddress false⟩⟩,
    ⟨.asynchronous thread 3 0 0,
      .mbarrier ⟨barrierAddress,.relaxed,.cta,.update (.arrive 1 false 0 false) none⟩⟩,
    controlEvent 4 sem (.wait waiting),loadEvent,
    ⟨.program ⟨thread,6,0,0⟩,.threadExit⟩] := rfl

def barrierObject : PhysicalByte := ⟨1,8⟩
def initRecord : MBarrierRecord := ⟨barrierAddress,.relaxed,.cta,.initialize .v0 1⟩
def arrivalRecord : MBarrierRecord :=
  ⟨barrierAddress,.relaxed,.cta,.update (.arrive 1 false 0 false) none⟩
def waitRecord (sem : MemorySemantics) : MBarrierRecord := ⟨barrierAddress,sem,.cta,.wait waiting⟩
def lifeAt : Nat → MBarrierLife
  | 0 => MBarrierLife.initial
  | 1 => ⟨0,some ⟨.v0,0,0,1,1,0,false,0⟩,fun _ => none⟩
  | _ => ⟨0,some ⟨.v0,1,1,1,1,0,false,0⟩,
      fun phase => if phase=0 then some (false,0) else none⟩
def matching : MBarrierMatching :=
  ⟨fun object => if object=barrierObject then [1,6,7] else [],
    fun object index => if object=barrierObject then lifeAt index else MBarrierLife.initial,fun _ => 0⟩

theorem initialize_transition : (lifeAt 0).apply 0 initRecord.operation=.ok (lifeAt 1) := rfl
theorem arrival_transition : (lifeAt 1).apply 0 arrivalRecord.operation=.ok (lifeAt 2) := rfl
theorem wait_transition (sem : MemorySemantics) :
    (lifeAt 2).apply 0 (waitRecord sem).operation=.ok (lifeAt 3) := rfl

theorem control_records (sem : MemorySemantics) (id : Nat) (record : MBarrierRecord)
    (h : (graph sem).mbarrier? id=some record) :
    (id=1 ∧ record=initRecord) ∨ (id=6 ∧ record=arrivalRecord) ∨ (id=7 ∧ record=waitRecord sem) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))))
  all_goals simp_all [ExecutionGraph.mbarrier?,ExecutionGraph.event?,event_inventory,
    controlEvent,loadEvent,initRecord,arrivalRecord,waitRecord]

theorem history_positions (object : PhysicalByte) (index id : Nat)
    (h : ExecutionGraph.mbarrierPosition matching object index id) :
    object=barrierObject ∧ ((index=0 ∧ id=1) ∨ (index=1 ∧ id=6) ∨ (index=2 ∧ id=7)) := by
  by_cases ho : object=barrierObject
  · subst object
    rcases index with _ | (_ | (_ | index)) <;>
      simp_all [ExecutionGraph.mbarrierPosition,matching]
  · simp [ExecutionGraph.mbarrierPosition,matching,ho] at h

#print axioms run_exit
#print axioms event_inventory
#print axioms arrival_transition


theorem history_program_order (sem : MemorySemantics) (object : PhysicalByte)
    (i j a b : Nat) (ha : ExecutionGraph.mbarrierPosition matching object i a)
    (hb : ExecutionGraph.mbarrierPosition matching object j b)
    (hpo : (graph sem).po a b) : i < j := by
  have hapos := history_positions object i a ha
  have hbpos := history_positions object j b hb
  clear ha hb
  obtain ⟨rfl,ha⟩ := hapos
  obtain ⟨_,hb⟩ := hbpos
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp_all [ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
    event_inventory,controlEvent,Event.programPoint,EventOrigin.programPoint,ProgramPoint.before]

theorem generated_control_protocol (sem : MemorySemantics)
    (hsem : sem=.acquire ∨ sem=.relaxed) : (graph sem).MBarrierProtocol matching := by
  constructor
  · intro object
    by_cases ho : object=barrierObject <;> simp [matching,ho]
  · intro id record h
    rcases control_records sem id record h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨barrierObject,0,rfl,rfl⟩
    · exact ⟨barrierObject,1,rfl,rfl⟩
    · exact ⟨barrierObject,2,rfl,rfl⟩
  · intro object index id hp
    obtain ⟨rfl,h⟩ := history_positions object index id hp
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨initRecord,rfl,rfl,by decide⟩
    · exact ⟨arrivalRecord,rfl,rfl,by decide⟩
    · refine ⟨waitRecord sem,rfl,rfl,?_⟩
      rcases hsem with rfl | rfl <;> decide
  · intro object
    by_cases ho : object=barrierObject <;> simp [matching,ho,lifeAt]
  · intro object index id record hp hr
    obtain ⟨rfl,h⟩ := history_positions object index id hp
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change some initRecord=some record at hr
      cases hr
      exact initialize_transition
    · change some arrivalRecord=some record at hr
      cases hr
      exact arrival_transition
    · change some (waitRecord sem)=some record at hr
      cases hr
      exact wait_transition sem
  · exact history_program_order sem
  · intro object index id record wait token hp hr hop ht
    rcases control_records sem id record hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases hop
    · cases hop
    · cases hop
      cases ht
  · intro object index id record count drop tx noComplete token state hp hr hop hs hpositive
    obtain ⟨rfl,h⟩ := history_positions object index id hp
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change some initRecord=some record at hr
      cases hr
      cases hop
    · change some arrivalRecord=some record at hr
      cases hr
      change some ⟨.v0,0,0,1,1,0,false,0⟩=some state at hs
      cases hs
      exact False.elim (Nat.not_lt_zero _ hpositive)
    · change some (waitRecord sem)=some record at hr
      cases hr
      cases hop

theorem own_tracking_arrival (sem : MemorySemantics) : (graph sem).copyMBarrierArrivalOf 5 6 := by
  exact ExecutionGraph.copyMBarrierControlEvents_arrival_in_context (graph sem)
    thread 3 barrierAddress true afterCopy.events
    [controlEvent 4 sem (.wait waiting),loadEvent,⟨.program ⟨thread,6,0,0⟩,.threadExit⟩] rfl

theorem tracking_arrival_outside_po (sem : MemorySemantics) :
    (∀ other,¬(graph sem).po 6 other) ∧ (∀ other,¬(graph sem).po other 6) :=
  ExecutionGraph.copyMBarrierControlEvents_arrival_outside_po (graph sem)
    thread 3 barrierAddress true afterCopy.events
    [controlEvent 4 sem (.wait waiting),loadEvent,⟨.program ⟨thread,6,0,0⟩,.threadExit⟩] rfl

theorem actual_copy_tracked (sem : MemorySemantics) :
    (graph sem).copyMBarrierTracks 2 5 6 :=
  ⟨⟨thread,2,0,0⟩,⟨⟨thread,2,0⟩,.group .copy⟩,rfl,rfl,
    ⟨⟨thread,2,0,0⟩,⟨thread,3,0,0⟩,rfl,rfl,rfl,by decide⟩,own_tracking_arrival sem⟩

theorem actual_wait_observes_arrival (sem : MemorySemantics) :
    (graph sem).observesCopyMBarrier matching 6 7 :=
  ⟨barrierObject,1,2,arrivalRecord,waitRecord sem,waiting,
    ⟨.v0,0,0,1,1,0,false,0⟩,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,
      Or.inl ⟨rfl,rfl⟩⟩

theorem actual_copy_effect_acquired :
    (graph .acquire).copyMBarrierAcquiringCompletion matching 4 7 := by
  refine ⟨2,5,6,waitRecord .acquire,?_,rfl,actual_copy_tracked .acquire,
    actual_wait_observes_arrival .acquire,rfl,rfl⟩
  exact ⟨⟨thread,2,0,0⟩,⟨⟨thread,2,0⟩,.group .copy⟩,
    ⟨.asynchronous thread 2 0 1,
      .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩⟩,rfl,rfl,rfl⟩

theorem actual_relaxed_wait_does_not_acquire :
    ¬(graph .relaxed).copyMBarrierAcquiringCompletion matching 4 7 :=
  ExecutionGraph.relaxed_wait_no_copy_mbarrier_publication (graph .relaxed)
    matching 4 7 (waitRecord .relaxed) rfl rfl

theorem shared_byte_resolves (i : Fin 8) :
    memory.layout (copyAccess.footprint.byteAt i)=some ⟨1,i.val⟩ := by
  have hi := i.isLt
  have hm : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
  simp [memory,copyAccess,Footprint.byteAt,BitVec.toNat_ofNat,hm,hi]
  omega

theorem acquired_copy_to_load (barriers : BarrierMatching) (i : Fin 8) :
    (graph .acquire).wgmmaAwareCause barriers matching ⟨1,i.val⟩ 4 8 := by
  have hm : (graph .acquire).memory? 4=some
      ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some copyAccess⟩ := rfl
  have hn : (graph .acquire).memory? 8=some
      ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some copyAccess,none⟩ := rfl
  have hw : (graph .acquire).accessesAddress 4 (copyAccess.footprint.byteAt i) ⟨1,i.val⟩ :=
    ⟨shared_byte_resolves i,_,copyAccess,hm,Or.inr rfl,copyAccess.footprint.at_mem i⟩
  have hr : (graph .acquire).accessesAddress 8 (copyAccess.footprint.byteAt i) ⟨1,i.val⟩ :=
    ⟨shared_byte_resolves i,_,copyAccess,hn,Or.inl rfl,copyAccess.footprint.at_mem i⟩
  have hpo : (graph .acquire).po 7 8 :=
    ⟨⟨thread,4,0,0⟩,⟨thread,5,0,0⟩,rfl,rfl,rfl,by decide⟩
  have hpublication : (graph .acquire).copyMBarrierCause matching
      ((graph .acquire).copyAwareBaseCausality barriers matching) ⟨1,i.val⟩ 4 8 :=
    ⟨7,_,_,actual_copy_effect_acquired,hw,hr,⟨_,hm,rfl⟩,⟨_,hn,rfl⟩,
      Or.inl ⟨rfl,(graph .acquire).po_into_copy_aware_base barriers matching hpo⟩⟩
  exact (graph .acquire).copy_aware_cause_subset_wgmma_cause barriers matching _
    ((graph .acquire).copy_mbarrier_publication_into_copy_aware_cause barriers matching _ _ _ hpublication)

#print axioms generated_control_protocol
#print axioms actual_copy_effect_acquired
#print axioms actual_relaxed_wait_does_not_acquire
#print axioms acquired_copy_to_load


theorem tracking_issue_only (sem : MemorySemantics) (id : Nat) (point : ProgramPoint)
    (record : AsyncIssueRecord) (address : ByteAddress) (increment : Bool)
    (hi : (graph sem).asyncIssue? id=some (point,record))
    (hc : record.completion=.copyMBarrier address increment) :
    id=5 ∧ increment=false := by
  have hid : id=2 ∨ id=5 := by
    rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))))
    all_goals simp_all [ExecutionGraph.asyncIssue?,ExecutionGraph.event?,event_inventory,
      controlEvent,loadEvent]
  rcases hid with rfl | rfl
  · change some (⟨thread,2,0,0⟩,⟨⟨thread,2,0⟩,.group .copy⟩)=some (point,record) at hi
    cases hi
    cases hc
  · change some (⟨thread,3,0,0⟩,⟨⟨thread,3,0⟩,.copyMBarrier barrierAddress false⟩)=some (point,record) at hi
    cases hi
    cases hc
    exact ⟨rfl,rfl⟩

theorem no_reservation (sem : MemorySemantics) (issue reserve : Nat) :
    ¬(graph sem).copyMBarrierReserveOf issue reserve := by
  rintro ⟨point,record,address,_,_,_,hi,hc,_⟩
  have h := (tracking_issue_only sem issue point record address true hi hc).2
  cases h

theorem arrival_only (sem : MemorySemantics) (issue arrival : Nat)
    (h : (graph sem).copyMBarrierArrivalOf issue arrival) : issue=5 ∧ arrival=6 := by
  obtain ⟨point,record,address,increment,control,hi,hc,heffect,hm,haddress,hop,_,_⟩ := h
  have hid := (tracking_issue_only sem issue point record address increment hi hc).1
  subst issue
  rcases control_records sem arrival control hm with ⟨_,rfl⟩ | ⟨rfl,_⟩ | ⟨_,rfl⟩
  · cases hop
  · exact ⟨rfl,rfl⟩
  · cases hop

theorem no_reservation_record (sem : MemorySemantics) (id : Nat)
    (control : MBarrierRecord) (count : Nat) (hm : (graph sem).mbarrier? id=some control) :
    control.operation ≠ .update (.expectArrival count) none := by
  rcases control_records sem id control hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  all_goals intro h; cases h

theorem generated_copy_mbarrier_protocol (sem : MemorySemantics) :
    (graph sem).CopyMBarrierProtocol matching := by
  constructor
  · intro issue point record address increment hi hc
    have hid := (tracking_issue_only sem issue point record address increment hi hc).1
    subst issue
    exact ⟨6,own_tracking_arrival sem⟩
  · intro issue a b ha hb
    exact (arrival_only sem issue a ha).2.trans (arrival_only sem issue b hb).2.symm
  · intro issue point record address hi hc
    have h := (tracking_issue_only sem issue point record address true hi hc).2
    cases h
  · intro issue a b ha _
    exact False.elim (no_reservation sem issue a ha)
  · intro issue reserve arrival hr _
    exact False.elim (no_reservation sem issue reserve hr)
  · intro id event control count drop tx noComplete token he hasync hk hop
    have hm : (graph sem).mbarrier? id=some control := by simp [ExecutionGraph.mbarrier?,he,hk]
    rcases control_records sem id control hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases hop
    · exact ⟨5,own_tracking_arrival sem⟩
    · cases hop
  · intro id control count hm hop
    exact False.elim (no_reservation_record sem id control count hm hop)

/-- Both variants have actual complete local executions and valid object and
copy-tracking protocols on those same graphs. RF/CO are placeholders here:
this is not a joint ComponentConsistent/ObservedExecution witness. -/
theorem actual_control_and_publication (profile : MachineProfile) :
    (MachineState.run (program .acquire) geometry coord profile memory oracle 6).status=.exited ∧
    (graph .acquire).MBarrierProtocol matching ∧
    (graph .acquire).CopyMBarrierProtocol matching ∧
    (graph .acquire).copyMBarrierAcquiringCompletion matching 4 7 ∧
    ∀ (barriers : BarrierMatching) (i : Fin 8),
      (graph .acquire).wgmmaAwareCause barriers matching ⟨1,i.val⟩ 4 8 := by
  refine ⟨?_,generated_control_protocol .acquire (Or.inl rfl),
    generated_copy_mbarrier_protocol .acquire,actual_copy_effect_acquired,acquired_copy_to_load⟩
  rw [run_exit profile .acquire (Or.inl rfl)]
  rfl

#print axioms generated_copy_mbarrier_protocol
#print axioms actual_control_and_publication

end PTX.Tests.CpAsyncMBarrierExecution
