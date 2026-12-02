import Common.PTX

/- Actual finite-allocation TMA execution and object completion protocols.
The original graph uses false rf/co for object-protocol checks only. The separate
observed graph has all 128 allocated global bytes and arbitrary rf/co/sc. Its
no-conflict/frame consequences are derived from the common memory laws; no
complete consistency witness, full source/ABI admission or migration is claimed. -/
namespace PTX.Tests.TmaDataExecution
open PTX.Model

def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def coord : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
   ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def thread : ThreadId := geometry.threadId coord
def state : MachineState := MachineState.initial geometry coord
def tile : TensorMap2D := ⟨.u64,0,2,1,16,2,1,1,.none⟩
def memory : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun a =>
    match a.space with
    | .global 0 => if 256 ≤ a.offset.toNat ∧ a.offset.toNat < 384 then some ⟨0,a.offset.toNat-256⟩ else none
    | .shared owner => if owner = thread.cta ∧ a.offset.toNat < 64 then some ⟨1,a.offset.toNat⟩ else none
    | _ => none⟩

def zero0 : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,0,8,by decide,by decide⟩,fun _ => .bits 0⟩
def zero8 : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,8,8,by decide,by decide⟩,fun _ => .bits 0⟩
def barrierAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,32,8,by decide,by decide⟩,fun _ => .bits 0⟩
def descriptorAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,256,128,by decide,by decide⟩,fun i => .tensorMapFragment tile i⟩

theorem zero0_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok zero0 := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem zero8_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 8
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok zero8 := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .sharedCTA 8 _ 8 ⟨.shared thread.cta,8⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem barrier_access_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 32
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok barrierAccess := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .sharedCTA 32 _ 8 ⟨.shared thread.cta,32⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem descriptor_access_valid :
    MachineState.makeMemoryAccess memory thread .generic 256
      ⟨128,by decide,fun i => .tensorMapFragment tile i⟩ 64 = .ok descriptorAccess := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .generic 256 _ 64 ⟨.global 0,256⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

def spec : Tma2DInstruction :=
  ⟨⟨.immediate (.bits 64 256),0⟩,.immediate (.bits 32 (BitVec.ofInt 32 (-2))),
    .immediate (.bits 32 0),⟨.immediate (.bits 64 0),0⟩,.sharedCTA,
    ⟨.immediate (.bits 64 32),0⟩,.sharedCTA,none⟩
def oracle : Oracle := fun q => if q = 0 then .tensorMap2D tile else .scalar (.bits 32 99)

theorem host_properties_valid : tile.valid := by decide

theorem zero_fill_elements_can_execute :
    ∃ events, state.tma2DElements geometry coord memory oracle spec tile (-2) 0 0 =
      .ok (1,events) := by
  have h0 := zero0_valid
  have h8 := zero8_valid
  dsimp [thread] at h0 h8
  refine ⟨?_,?_⟩
  swap
  simp [MachineState.tma2DElements,MachineState.tmaElementStep,List.foldlM_cons,List.foldlM_nil,List.range_succ,
    tile,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,TensorMap2D.sourceByte,
    TensorMap2D.sharedByte,swizzle16,Swizzle16Mode.sourceMask,spec,state,MachineState.initial,h0,h8,
    pure,bind,Except.bind,Except.pure]
  rfl


theorem zero_fill_instruction_can_execute :
    ∃ next, state.evalTma2D geometry coord memory oracle spec = .ok next ∧
      next.query = 1 ∧ next.events.length = 7 := by
  obtain ⟨events,he⟩ := zero_fill_elements_can_execute
  have hlen : events.length = 2 := by
    have ha := MachineState.tma2DElements_accounting state geometry coord memory oracle spec
      tile (-2) 0 0 1 events he
    have hc : MachineState.tmaReadCount tile (-2) 0 (List.range tile.elements) = 0 := by decide
    rw [hc] at ha
    simpa [tile,TensorMap2D.elements,TensorMap2D.rows] using ha.2
  have hn := he
  dsimp [state,MachineState.initial,spec,tile] at hn
  have hb := barrier_access_valid
  have hd := descriptor_access_valid
  dsimp [thread,tile] at hb hd
  refine ⟨?_,?_,?_,?_⟩
  rotate_left 1
  · simp [MachineState.evalTma2D,MachineState.readTensorMap2D,oracle,state,
      MachineState.initial,spec,tile,TensorElementType.transportSupported,TensorElementType.bytes,
      TensorMap2D.valid,
      MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,MachineState.bits,
      MachineState.mbarrierAddress,MachineState.tensorMapRead,
      MBarrierInstruction.targetOwnerValid,barrierAccess,descriptorAccess,hb,hd,hn,
      pure,bind,Except.bind,Except.pure]
    rfl
  · rfl
  · simp [MachineState.advance,tma2DEvents_length,hlen]



def barrierAddress : ByteAddress := ⟨.shared thread.cta,32⟩
def pointer32 : MemoryOperand := ⟨.immediate (.bits 64 32),0⟩
def initializeSpec : MBarrierInstruction :=
  ⟨.sharedCTA,pointer32,.relaxed,.cta,.initialize .v0 (.immediate (.bits 32 1))⟩
def arriveSpec : MBarrierInstruction :=
  ⟨.sharedCTA,pointer32,.release,.cta,
    .arrive (.immediate (.bits 32 1)) false (some (.immediate (.bits 32 16))) false none⟩
def waitSpec : MBarrierInstruction :=
  ⟨.sharedCTA,pointer32,.acquire,.cta,
    .wait .primary true (.immediate (.bits 32 0)) 0 none true none⟩
def sequenceOracle : Oracle := fun q =>
  if q = 0 then .tensorMap2D tile
  else if q = 1 then .scalar (.predicate true) else .scalar (.bits 32 99)
def controlEvent (instruction : Nat) (sem : MemorySemantics) (operation : MBarrierOperation) :
    Event SymbolicByte :=
  ⟨.program ⟨thread,instruction,0,0⟩,.mbarrier ⟨barrierAddress,sem,.cta,operation⟩⟩
def afterInit : MachineState :=
  {state with events := state.events++[controlEvent 1 .relaxed (.initialize .v0 1)]}.advance
def afterArrive : MachineState :=
  {afterInit with events := afterInit.events++
    [controlEvent 2 .release (.update (.arrive 1 false 16 false) none)]}.advance

theorem actual_initialize :
    state.evalMBarrier geometry coord memory sequenceOracle initializeSpec = .ok afterInit := by
  have hb := barrier_access_valid
  dsimp [thread] at hb
  simp [MachineState.evalMBarrier,initializeSpec,pointer32,
    MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
    MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
    MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
    MachineState.pointerBits,MachineState.uint32Operand,MachineState.bits,
    afterInit,controlEvent,barrierAddress,state,MachineState.initial,barrierAccess,hb,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_arrive_expect_tx :
    afterInit.evalMBarrier geometry coord memory sequenceOracle arriveSpec = .ok afterArrive := by
  have hb := barrier_access_valid
  dsimp [thread] at hb
  simp [MachineState.evalMBarrier,arriveSpec,pointer32,
    MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
    MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
    MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
    MachineState.pointerBits,MachineState.uint32Operand,MachineState.bits,
    afterArrive,controlEvent,barrierAddress,afterInit,state,MachineState.initial,
    MachineState.advance,barrierAccess,hb,pure,bind,Except.bind,Except.pure]
  rfl

def zeroData (instruction : Nat) : List (Event SymbolicByte) :=
  [⟨.asynchronous thread instruction 0 2,
     .memory ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero0⟩⟩,
   ⟨.asynchronous thread instruction 0 4,
     .memory ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero8⟩⟩]
def descriptorEvent (instruction : Nat) : Event SymbolicByte :=
  ⟨.asynchronous thread instruction 1 0,
     .memory ⟨.gpuThread thread,.load,⟨.weak,none,.tensormap⟩,some descriptorAccess,none⟩⟩

theorem zero_elements_exact (s : MachineState) :
    s.tma2DElements geometry coord memory sequenceOracle spec tile (-2) 0 0 =
      .ok (s.query+1,zeroData s.instruction) := by
  have h0 := zero0_valid
  have h8 := zero8_valid
  dsimp [thread] at h0 h8
  simp [MachineState.tma2DElements,MachineState.tmaElementStep,List.foldlM_cons,List.foldlM_nil,
    List.range_succ,tile,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,
    TensorMap2D.sourceByte,TensorMap2D.sharedByte,swizzle16,Swizzle16Mode.sourceMask,
    spec,h0,h8,zeroData,pure,bind,Except.bind,Except.pure]
  rfl

def afterTma : MachineState :=
  {afterArrive with query := 1,events := afterArrive.events++(tma2DEvents thread 3 barrierAddress tile (descriptorEvent 3) (zeroData 3))}.advance

theorem actual_tma_after_arrival :
    afterArrive.evalTma2D geometry coord memory sequenceOracle spec = .ok afterTma := by
  have he := zero_elements_exact afterArrive
  dsimp [afterArrive,afterInit,state,MachineState.initial,MachineState.advance,spec,tile] at he
  have hb := barrier_access_valid
  have hd := descriptor_access_valid
  dsimp [thread,tile] at hb hd
  simp [MachineState.evalTma2D,MachineState.readTensorMap2D,sequenceOracle,
    afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
    spec,tile,TensorElementType.transportSupported,TensorElementType.bytes,TensorMap2D.valid,
    MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,MachineState.bits,
    MachineState.mbarrierAddress,MachineState.tensorMapRead,MBarrierInstruction.targetOwnerValid,
    barrierAccess,descriptorAccess,hb,hd,he,afterTma,descriptorEvent,barrierAddress,
    pure,bind,Except.bind,Except.pure]
  rfl

def afterWait : MachineState :=
  (({afterTma with query := 2,events := afterTma.events++
    [controlEvent 4 .acquire (.wait ⟨.primary,.parity 0,true,none⟩)]}).write 0 (.predicate true)).advance

theorem actual_successful_wait :
    afterTma.evalMBarrier geometry coord memory sequenceOracle waitSpec = .ok afterWait := by
  have hb := barrier_access_valid
  dsimp [thread] at hb
  simp [MachineState.evalMBarrier,waitSpec,pointer32,
    MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
    MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
    MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
    MachineState.pointerBits,MachineState.bits,MachineState.readOracle,
    sequenceOracle,afterWait,controlEvent,barrierAddress,
    afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
    barrierAccess,hb,pure,bind,Except.bind,Except.pure]
  rfl



def program : List Instruction :=
  [⟨none,.mbarrier initializeSpec⟩,⟨none,.mbarrier arriveSpec⟩,
   ⟨none,.tma2D spec⟩,⟨none,.mbarrier waitSpec⟩,⟨none,.scalar .exit⟩]

theorem run_one (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory sequenceOracle 1 = afterInit := by
  change state.step geometry coord profile memory sequenceOracle ⟨none,.mbarrier initializeSpec⟩ = afterInit
  simp only [MachineState.step,MachineState.evalOpcode,actual_initialize]
  rfl

theorem run_two (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory sequenceOracle 2 = afterArrive := by
  change MachineState.tick program geometry coord profile memory sequenceOracle
    (MachineState.run program geometry coord profile memory sequenceOracle 1) = afterArrive
  rw [run_one]
  change afterInit.step geometry coord profile memory sequenceOracle ⟨none,.mbarrier arriveSpec⟩ = afterArrive
  simp only [MachineState.step,MachineState.evalOpcode,actual_arrive_expect_tx]
  rfl

theorem run_three (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory sequenceOracle 3 = afterTma := by
  change MachineState.tick program geometry coord profile memory sequenceOracle
    (MachineState.run program geometry coord profile memory sequenceOracle 2) = afterTma
  rw [run_two]
  change afterArrive.step geometry coord profile memory sequenceOracle ⟨none,.tma2D spec⟩ = afterTma
  simp only [MachineState.step,MachineState.evalOpcode,actual_tma_after_arrival]
  rfl

theorem run_four (profile : MachineProfile) :
    MachineState.run program geometry coord profile memory sequenceOracle 4 = afterWait := by
  change MachineState.tick program geometry coord profile memory sequenceOracle
    (MachineState.run program geometry coord profile memory sequenceOracle 3) = afterWait
  rw [run_three]
  change afterTma.step geometry coord profile memory sequenceOracle ⟨none,.mbarrier waitSpec⟩ = afterWait
  simp only [MachineState.step,MachineState.evalOpcode,actual_successful_wait]
  rfl

theorem run_five_exits (profile : MachineProfile) :
    (MachineState.run program geometry coord profile memory sequenceOracle 5).status = .exited := by
  change (MachineState.tick program geometry coord profile memory sequenceOracle
    (MachineState.run program geometry coord profile memory sequenceOracle 4)).status = .exited
  rw [run_four]
  change (afterWait.step geometry coord profile memory sequenceOracle ⟨none,.scalar .exit⟩).status = .exited
  rfl

theorem run_five_events (profile : MachineProfile) :
    (MachineState.run program geometry coord profile memory sequenceOracle 5).events =
      afterWait.events++[⟨.program ⟨thread,5,0,0⟩,.threadExit⟩] := by
  change (MachineState.tick program geometry coord profile memory sequenceOracle
    (MachineState.run program geometry coord profile memory sequenceOracle 4)).events = _
  rw [run_four]
  change (afterWait.step geometry coord profile memory sequenceOracle ⟨none,.scalar .exit⟩).events = _
  rfl



theorem only_thread (t : ThreadCoord geometry) : t = coord := by
  rcases t with ⟨⟨bx,byy,bz⟩,⟨tx,ty,tz⟩⟩
  have hbx : bx = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have hby : byy = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have hbz : bz = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have htx : tx = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have hty : ty = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  have htz : tz = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance _ _
  cases hbx; cases hby; cases hbz; cases htx; cases hty; cases htz
  rfl

def initialBytes (byte : PhysicalByte) : SymbolicByte :=
  if byte.allocation = 0 then
    if h : byte.offset < 128 then .tensorMapFragment tile ⟨byte.offset,h⟩ else .bits 0
  else .bits 0
def kernel (profile : MachineProfile) : KernelLaunch :=
  ⟨program,geometry,profile,memory,initialBytes⟩
def execution (profile : MachineProfile) : ExecutionCandidate (kernel profile) :=
  ⟨fun _ => sequenceOracle,fun _ => 5⟩

theorem actual_execution_complete (profile : MachineProfile) :
    (execution profile).Complete := by
  intro t
  have ht : t = coord := only_thread t
  subst t
  exact run_five_exits profile

def rawEvents : List (Event SymbolicByte) :=
  afterWait.events++[⟨.program ⟨thread,5,0,0⟩,.threadExit⟩]

theorem actual_thread_events (profile : MachineProfile) (t : ThreadCoord geometry) :
    (execution profile).threadEvents t = rawEvents := by
  have ht : t = coord := only_thread t
  subst t
  exact run_five_events profile

theorem actual_execution_events (profile : MachineProfile) :
    (execution profile).events = rawEvents := by
  have ht : geometry.threadCoords = [coord] := by rfl
  change geometry.threadCoords.flatMap (fun t : ThreadCoord geometry =>
    (execution profile).threadEvents t) = rawEvents
  rw [ht]
  simp [actual_thread_events]

noncomputable def graph (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  { events := [⟨.boundary geometry.launch,.boundary .kernelStart⟩] ++
      (execution profile).events ++
      [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]
    layout := memory.layout
    initial := initialBytes
    rf := fun _ _ _ => False
    co := fun _ _ _ => False
    sc := fun _ _ => False }

theorem actual_graph_events (profile : MachineProfile) :
    (graph profile).events =
      [⟨.boundary geometry.launch,.boundary .kernelStart⟩] ++ rawEvents ++
        [⟨.boundary geometry.launch,.boundary .kernelEnd⟩] := by
  simp [graph,actual_execution_events]



/- rawEvents is a proved normal form of the actual interpreter execution.
The reduced graph is equal to graph profile, not an alternative interpreter. -/
def reducedGraph : ExecutionGraph SymbolicByte :=
  { events := [⟨.boundary geometry.launch,.boundary .kernelStart⟩] ++ rawEvents ++
      [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]
    layout := memory.layout
    initial := initialBytes
    rf := fun _ _ _ => False
    co := fun _ _ _ => False
    sc := fun _ _ => False }

theorem graph_eq_reduced (profile : MachineProfile) : graph profile = reducedGraph := by
  simp [graph,reducedGraph,actual_execution_events]

def barrierObject : PhysicalByte := ⟨1,32⟩
def initRecord : MBarrierRecord := ⟨barrierAddress,.relaxed,.cta,.initialize .v0 1⟩
def arrival : MBarrierRecord :=
  ⟨barrierAddress,.release,.cta,.update (.arrive 1 false 16 false) none⟩
def completion : MBarrierRecord :=
  ⟨barrierAddress,.release,.cluster,.update (.completeTx 16) none⟩
def success : MBarrierWaitRecord := ⟨.primary,.parity 0,true,none⟩
def waiting : MBarrierRecord := ⟨barrierAddress,.acquire,.cta,.wait success⟩

def lifeAt : Nat → MBarrierLife
  | 0 => MBarrierLife.initial
  | 1 => ⟨0,some ⟨.v0,0,0,1,1,0,false,0⟩,fun _ => none⟩
  | 2 => ⟨0,some ⟨.v0,0,0,1,0,16,false,0⟩,fun _ => none⟩
  | _ => ⟨0,some ⟨.v0,1,1,1,1,0,false,0⟩,
      fun phase => if phase = 0 then some (false,0) else none⟩
def matching : MBarrierMatching :=
  ⟨fun object => if object = barrierObject then [2,3,9,10] else [],
    fun object index => if object = barrierObject then lifeAt index else MBarrierLife.initial,
    fun _ => 0⟩

theorem initialize_transition : (lifeAt 0).apply 0 initRecord.operation = .ok (lifeAt 1) := rfl
theorem arrive_transition : (lifeAt 1).apply 0 arrival.operation = .ok (lifeAt 2) := rfl
theorem implicit_complete_transition : (lifeAt 2).apply 0 completion.operation = .ok (lifeAt 3) := rfl
theorem acquire_wait_transition : (lifeAt 3).apply 0 waiting.operation = .ok (lifeAt 4) := rfl

theorem actual_control_records (id : Nat) (record : MBarrierRecord)
    (h : reducedGraph.mbarrier? id = some record) :
    (id = 2 ∧ record = initRecord) ∨ (id = 3 ∧ record = arrival) ∨
      (id = 9 ∧ record = completion) ∨ (id = 10 ∧ record = waiting) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))))))) <;>
    simp_all [ExecutionGraph.mbarrier?,ExecutionGraph.event?,reducedGraph,rawEvents,
      afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
      MachineState.write,controlEvent,tma2DEvents,zeroData,descriptorEvent,
      initRecord,arrival,completion,waiting,success,tile,TensorMap2D.transferBytes,
      TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes]

theorem control_history_positions (object : PhysicalByte) (index id : Nat)
    (h : ExecutionGraph.mbarrierPosition matching object index id) :
    object = barrierObject ∧
      ((index = 0 ∧ id = 2) ∨ (index = 1 ∧ id = 3) ∨
        (index = 2 ∧ id = 9) ∨ (index = 3 ∧ id = 10)) := by
  by_cases ho : object = barrierObject
  · subst object
    rcases index with _ | (_ | (_ | (_ | index))) <;>
      simp_all [ExecutionGraph.mbarrierPosition,matching]
  · simp [ExecutionGraph.mbarrierPosition,matching,ho] at h


theorem generated_control_protocol :
    reducedGraph.MBarrierProtocol matching := by
  constructor
  · intro object
    by_cases ho : object = barrierObject <;> simp [matching, ho]
  · intro id record h
    rcases actual_control_records id record h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨barrierObject, 0, rfl, rfl⟩
    · exact ⟨barrierObject, 1, rfl, rfl⟩
    · exact ⟨barrierObject, 2, rfl, rfl⟩
    · exact ⟨barrierObject, 3, rfl, rfl⟩
  · intro object index id h
    have hh := control_history_positions object index id h
    clear h
    obtain ⟨rfl, h⟩ := hh
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨initRecord, rfl, rfl, by decide⟩
    · exact ⟨arrival, rfl, rfl, by decide⟩
    · exact ⟨completion, rfl, rfl, by decide⟩
    · exact ⟨waiting, rfl, rfl, by decide⟩
  · intro object
    by_cases ho : object = barrierObject <;> simp [matching, ho, lifeAt]
  · intro object index id record hp hr
    have hh := control_history_positions object index id hp
    clear hp
    obtain ⟨rfl, h⟩ := hh
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have heq : record = initRecord := Option.some.inj hr.symm
      subst record
      exact initialize_transition
    · have heq : record = arrival := Option.some.inj hr.symm
      subst record
      exact arrive_transition
    · have heq : record = completion := Option.some.inj hr.symm
      subst record
      exact implicit_complete_transition
    · have heq : record = waiting := Option.some.inj hr.symm
      subst record
      exact acquire_wait_transition
  · intro object i j a b ha hb hpo
    have hhA := control_history_positions object i a ha
    have hhB := control_history_positions object j b hb
    clear ha hb
    obtain ⟨rfl, ha⟩ := hhA
    have hb := hhB.2
    clear hhB
    rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp_all [ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
        reducedGraph,rawEvents,afterWait,afterTma,afterArrive,afterInit,state,
        MachineState.initial,MachineState.advance,MachineState.write,
        controlEvent,tma2DEvents,zeroData,descriptorEvent,
        Event.programPoint,EventOrigin.programPoint,ProgramPoint.before,
        tile,TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes]
  · intro object index id record wait token hp hr hop ht
    rcases actual_control_records id record hr with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [initRecord, arrival, completion, waiting] at hop
    cases hop
    cases ht
  · intro object index id record count drop tx noComplete token state hp hr hop hs hpositive
    have hh := control_history_positions object index id hp
    clear hp
    obtain ⟨rfl, hh⟩ := hh
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      rcases actual_control_records _ record hr with
        ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      all_goals try simp at h
      all_goals try simp [initRecord, arrival, completion, waiting] at hop
    have heq : state = ⟨.v0, 0, 0, 1, 1, 0, false, 0⟩ :=
      Option.some.inj hs.symm
    subst state
    exact False.elim (Nat.lt_irrefl 0 hpositive)


def dataIssue : AsyncIssueRecord := ⟨⟨thread,3,0⟩,.mbarrier barrierAddress 16⟩
def implicitCompleteEvent : Event SymbolicByte :=
  ⟨.asynchronous thread 3 0 5,.mbarrier completion⟩
def acquireWaitEvent : Event SymbolicByte := controlEvent 4 .acquire (.wait success)

theorem own_complete_tx : reducedGraph.bulkCompleteTxOf 4 9 := by
  exact ⟨⟨thread,3,0,0⟩,dataIssue,barrierAddress,16,completion,rfl,rfl,
    ⟨⟨thread,3,0,0⟩,dataIssue,implicitCompleteEvent,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem wait_observes_actual_completed_phase :
    reducedGraph.observesBulkCompletion matching 4 10 := by
  exact ⟨9,barrierObject,2,3,completion,waiting,success,
    ⟨.v0,0,0,1,0,16,false,0⟩,own_complete_tx,
    rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem actual_completion_release_in_wait_scope : reducedGraph.strong 9 10 := by
  exact ⟨implicitCompleteEvent,acquireWaitEvent,rfl,rfl,
    ⟨Or.inr (Or.inr ⟨.cluster,.cta,rfl,rfl,rfl,rfl⟩),rfl⟩⟩

theorem zero_data_effect_is_acquired (effect : Nat)
    (heffect : reducedGraph.asyncEffectOf 4 effect)
    (hmemory : (reducedGraph.memory? effect).isSome) :
    reducedGraph.bulkAcquiringCompletion matching effect 10 := by
  exact ⟨4,waiting,heffect,hmemory,wait_observes_actual_completed_phase,
    ⟨9,own_complete_tx,actual_completion_release_in_wait_scope⟩,rfl,rfl⟩

theorem zero_write0_is_acquired : reducedGraph.bulkAcquiringCompletion matching 7 10 := by
  apply zero_data_effect_is_acquired
  · exact ⟨⟨thread,3,0,0⟩,dataIssue,(zeroData 3)[0]'(by decide),rfl,rfl,rfl⟩
  · rfl

theorem zero_write8_is_acquired : reducedGraph.bulkAcquiringCompletion matching 8 10 := by
  apply zero_data_effect_is_acquired
  · exact ⟨⟨thread,3,0,0⟩,dataIssue,(zeroData 3)[1]'(by decide),rfl,rfl,rfl⟩
  · rfl

theorem descriptor_pair_from_actual_tma :
    reducedGraph.tmaDescriptorReadOf 4 6 := by
  have hevents : reducedGraph.events =
      [⟨.boundary geometry.launch,.boundary .kernelStart⟩] ++ afterTma.events ++
      [acquireWaitEvent,⟨.program ⟨thread,5,0,0⟩,.threadExit⟩,
        ⟨.boundary geometry.launch,.boundary .kernelEnd⟩] := rfl
  obtain ⟨_,_,hp⟩ := ExecutionGraph.evalTma2D_descriptor_pair_in_context reducedGraph
    afterArrive afterTma geometry coord memory sequenceOracle spec
      [⟨.boundary geometry.launch,.boundary .kernelStart⟩]
      [acquireWaitEvent,⟨.program ⟨thread,5,0,0⟩,.threadExit⟩,
        ⟨.boundary geometry.launch,.boundary .kernelEnd⟩]
      actual_tma_after_arrival hevents
  exact hp

theorem descriptor_read_is_completed_by_data_wait :
    reducedGraph.tmaDescriptorAcquiringCompletion matching 6 10 := by
  exact ⟨4,waiting,descriptor_pair_from_actual_tma,wait_observes_actual_completed_phase,
    ⟨9,own_complete_tx,actual_completion_release_in_wait_scope⟩,rfl,rfl⟩

theorem actual_graph_mbarrier_protocol (profile : MachineProfile) :
    (graph profile).MBarrierProtocol matching := by
  rw [graph_eq_reduced]
  exact generated_control_protocol

theorem actual_graph_own_complete_tx (profile : MachineProfile) :
    (graph profile).bulkCompleteTxOf 4 9 := by
  rw [graph_eq_reduced]
  exact own_complete_tx

theorem actual_graph_data_and_descriptor_complete (profile : MachineProfile) :
    (graph profile).bulkAcquiringCompletion matching 7 10 ∧
    (graph profile).bulkAcquiringCompletion matching 8 10 ∧
    (graph profile).tmaDescriptorAcquiringCompletion matching 6 10 := by
  rw [graph_eq_reduced]
  exact ⟨zero_write0_is_acquired,zero_write8_is_acquired,descriptor_read_is_completed_by_data_wait⟩



def descriptorIssue : AsyncIssueRecord := ⟨⟨thread,3,1⟩,.group .bulkCopy⟩

theorem actual_async_issues (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (h : reducedGraph.asyncIssue? id = some (point,record)) :
    (id = 4 ∧ point = ⟨thread,3,0,0⟩ ∧ record = dataIssue) ∨
      (id = 5 ∧ point = ⟨thread,3,1,0⟩ ∧ record = descriptorIssue) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))))))) <;>
    simp_all [ExecutionGraph.asyncIssue?,ExecutionGraph.event?,reducedGraph,rawEvents,
      afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
      MachineState.write,controlEvent,tma2DEvents,zeroData,descriptorEvent,dataIssue,descriptorIssue,
      tile,TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes]

theorem only_actual_complete_tx (id : Nat) (record : MBarrierRecord) (count : Nat)
    (hm : reducedGraph.mbarrier? id = some record)
    (hop : record.operation = .update (.completeTx count) none) :
    id = 9 ∧ record = completion ∧ count = 16 := by
  rcases actual_control_records id record hm with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals cases hop
  exact ⟨rfl,rfl,rfl⟩

theorem generated_bulk_completion_protocol : reducedGraph.BulkCompletionProtocol := by
  constructor
  · intro issue point record address bytes hi hc
    rcases actual_async_issues issue point record hi with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · cases hc
      exact ⟨9,own_complete_tx⟩
    · cases hc
  · intro issue a b ha hb
    obtain ⟨_,_,_,_,controlA,_,_,_,hma,_,hopa,_,_⟩ := ha
    obtain ⟨_,_,_,_,controlB,_,_,_,hmb,_,hopb,_,_⟩ := hb
    obtain ⟨ha,_,_⟩ := only_actual_complete_tx a controlA _ hma hopa
    obtain ⟨hb,_,_⟩ := only_actual_complete_tx b controlB _ hmb hopb
    exact ha.trans hb.symm
  · intro id event record count he ha hk hop
    have hm : reducedGraph.mbarrier? id = some record := by
      simp [ExecutionGraph.mbarrier?,he,hk]
    obtain ⟨rfl,rfl,rfl⟩ := only_actual_complete_tx id record count hm hop
    exact ⟨4,own_complete_tx⟩

theorem actual_graph_bulk_completion_protocol (profile : MachineProfile) :
    (graph profile).BulkCompletionProtocol := by
  rw [graph_eq_reduced]
  exact generated_bulk_completion_protocol

theorem actual_complete_tx_has_no_issue_order_edge (profile : MachineProfile) :
    ¬ (graph profile).asyncIssueOrder 4 9 := by
  rw [graph_eq_reduced]
  exact ExecutionGraph.mbarrier_is_not_async_issue_order _ 4 9 completion rfl




/- Keep every allocated global byte, including the full opaque descriptor.
The following graph is the SAME actual interpreter execution plus observers.
Its frame theorem is conditional on common memory laws; existence of a full
CandidateConstraints witness is a separate outstanding obligation. -/
def observationSite (i : Fin 128) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 (256+i.val)⟩,⟨0,i.val⟩⟩
def observationSites : List GlobalObservationSite :=
  (List.finRange 128).map observationSite

theorem observation_site_resolves (i : Fin 128) :
    memory.layout (observationSite i).address = some (observationSite i).physical := by
  have hi := i.isLt
  simp [memory,observationSite,BitVec.toNat_ofNat]
  omega

theorem observation_sites_unique :
    (observationSites.map GlobalObservationSite.physical).Nodup := by
  rw [observationSites,List.map_map]
  apply (List.nodup_finRange 128).map
  intro a b h
  apply Fin.ext
  exact congrArg PhysicalByte.offset h

def observationDomain : GlobalObservationDomain memory.layout :=
  { sites := observationSites
    global := by
      intro site hs
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      exact ⟨0,rfl⟩
    resolved := by
      intro site hs
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      exact observation_site_resolves i
    unique := observation_sites_unique
    covers := by
      intro device offset physical h
      cases device with
      | succ d => simp [memory] at h
      | zero =>
        have hs : 256 ≤ offset.toNat ∧ offset.toNat < 384 := by
          by_contra hn
          simp [memory,hn] at h
        have heq : physical = ⟨0,offset.toNat-256⟩ := by
          simpa [memory,hs] using h.symm
        subst physical
        rw [observationSites,List.map_map]
        apply List.mem_map.mpr
        exact ⟨⟨offset.toNat-256,by omega⟩,by simp,rfl⟩ }

def observedExecution (profile : MachineProfile) (values : PhysicalByte → SymbolicByte) :
    ObservedExecution (kernel profile) :=
  ⟨execution profile,observationDomain,values⟩

theorem actual_observed_events (profile : MachineProfile) (values : PhysicalByte → SymbolicByte) :
    (observedExecution profile values).events =
      reducedGraph.events ++
        observationSites.map (fun site => observerEvent geometry.launch site (values site.physical)) := by
  simp only [ObservedExecution.events,ObservedExecution.observerEvents,observedExecution]
  rw [actual_execution_events]
  rfl

theorem raw_write_accesses (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte)
    (he : event ∈ reducedGraph.events) (hm : event.memory? = some operation)
    (hw : operation.write = some access) :
    access = zero0 ∨ access = zero8 := by
  simp only [reducedGraph,rawEvents,afterWait,afterTma,afterArrive,afterInit,state,
    MachineState.initial,MachineState.advance,MachineState.write,tma2DEvents,zeroData,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  simp only [or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Event.memory?,controlEvent,descriptorEvent] at hm
  all_goals cases hm
  all_goals cases hw
  all_goals first | exact Or.inl rfl | exact Or.inr rfl


theorem zero_access_is_shared (access : MemoryAccess SymbolicByte)
    (ha : access = zero0 ∨ access = zero8) (byte : PhysicalByte) (value : SymbolicByte)
    (h : access.atPhysical memory.layout byte value) :
    byte.allocation = 1 := by
  rcases h with ⟨⟨space,offset⟩,hv,hl⟩
  have hs : space = .shared thread.cta := by
    rcases ha with rfl | rfl
    all_goals
      by_contra hn
      simp [MemoryAccess.atAddress,Footprint.contains,zero0,zero8,hn] at hv
  subst space
  simp only [memory] at hl
  split at hl
  · cases hl
    rfl
  · cases hl

noncomputable def observedGraph (profile : MachineProfile) (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ExecutionGraph SymbolicByte :=
  (observedExecution profile values).toGraph rf co sc

theorem observed_write_accesses (profile : MachineProfile) (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (hm : (observedGraph profile values rf co sc).memory? id = some operation)
    (hw : operation.write = some access) :
    access = zero0 ∨ access = zero8 := by
  obtain ⟨event,he,hop⟩ : ∃ event,
      (observedGraph profile values rf co sc).event? id = some event ∧
      event.memory? = some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  have hmem := List.mem_of_getElem? he
  change event ∈ (observedExecution profile values).events at hmem
  rw [actual_observed_events] at hmem
  rcases List.mem_append.mp hmem with hraw | hobs
  · exact raw_write_accesses event operation access hraw hop hw
  · obtain ⟨site,_,rfl⟩ := List.mem_map.mp hobs
    simp only [observerEvent,Event.memory?] at hop
    cases hop
    cases hw

theorem observed_no_global_writes (profile : MachineProfile) (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) (hg : byte.allocation = 0) :
    ¬ (observedGraph profile values rf co sc).toByteGraph.writes id byte value := by
  rintro ⟨operation,hm,access,hw,hphysical⟩
  have ha := observed_write_accesses profile values rf co sc id operation access hm hw
  have hs := zero_access_is_shared access ha byte value hphysical
  omega

theorem global_observation_untainted (profile : MachineProfile) (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat) (id : Nat) (byte : PhysicalByte)
    (hg : byte.allocation = 0) :
    ¬ (observedGraph profile values rf co sc).toByteGraph.tainted po cause id byte := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact observed_no_global_writes profile values rf co sc w byte v hg hw
  · exact observed_no_global_writes profile values rf co sc w byte v hg hw


theorem actual_global_observer_read (profile : MachineProfile) (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (site : GlobalObservationSite) (hs : site ∈ observationSites) :
    ∃ id, (observedGraph profile values rf co sc).toByteGraph.reads
      id site.physical (values site.physical) := by
  have hm : observerEvent geometry.launch site (values site.physical) ∈
      (observedExecution profile values).events := by
    rw [actual_observed_events]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨site,hs,rfl⟩)
  obtain ⟨id,hid⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨operation,access,hop,hr,hphysical⟩ :=
    (observedExecution profile values).observer_reads_site site hs
  refine ⟨id,operation,?_,access,hr,hphysical⟩
  change ((observedExecution profile values).events[id]?.bind Event.memory?) = some operation
  rw [hid]
  exact hop

theorem globals_preserved_from_memory_laws (profile : MachineProfile)
    (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (sources : (observedGraph profile values rf co sc).toByteGraph.ReadSourceLaw po cause)
    (agreement : (observedGraph profile values rf co sc).toByteGraph.ValueAgreement po cause) :
    ∀ byte ∈ observationSites.map GlobalObservationSite.physical,
      values byte = initialBytes byte := by
  intro byte hb
  obtain ⟨site,hs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  have hsite : observationSite i ∈ observationSites := by simp [observationSites]
  obtain ⟨id,hr⟩ := actual_global_observer_read profile values rf co sc (observationSite i) hsite
  exact ByteGraph.observer_value_of_no_write _ po cause sources agreement
    id (observationSite i).physical (values (observationSite i).physical) hr
    (global_observation_untainted profile values rf co sc po cause id _ rfl)
    (fun w v => observed_no_global_writes profile values rf co sc w _ v rfl)

theorem actual_observed_global_frame (profile : MachineProfile)
    (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (sources : (observedGraph profile values rf co sc).toByteGraph.ReadSourceLaw po cause)
    (agreement : (observedGraph profile values rf co sc).toByteGraph.ValueAgreement po cause) :
    (observedExecution profile values).observe = initialBytes := by
  funext byte
  by_cases hb : byte ∈ observationSites.map GlobalObservationSite.physical
  · have hp := globals_preserved_from_memory_laws profile values rf co sc po cause
      sources agreement byte hb
    simpa [ObservedExecution.observe,observedExecution,observationDomain,hb] using hp
  · simp [ObservedExecution.observe,observedExecution,observationDomain,hb,kernel]


theorem reduced_write_cases (id : Nat) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (hm : reducedGraph.memory? id = some operation)
    (hw : operation.write = some access) :
    (id = 7 ∧ access = zero0) ∨ (id = 8 ∧ access = zero8) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))))))))
  all_goals simp only [ExecutionGraph.memory?,ExecutionGraph.event?,reducedGraph,rawEvents,
    afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
    MachineState.write,tma2DEvents,zeroData,descriptorEvent,controlEvent,
    List.getElem?_append,List.length_cons,List.length_nil,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Event.memory?] at hm
  all_goals try norm_num at hm
  all_goals try cases hm
  all_goals try cases hw
  all_goals simp

theorem actual_observed_write_cases (profile : MachineProfile) (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (hm : (observedGraph profile values rf co sc).memory? id = some operation)
    (hw : operation.write = some access) :
    (id = 7 ∧ access = zero0) ∨ (id = 8 ∧ access = zero8) := by
  by_cases hi : id < 13
  · have hp : (observedGraph profile values rf co sc).event? id = reducedGraph.event? id := by
      change (observedExecution profile values).events[id]? = reducedGraph.events[id]?
      rw [actual_observed_events]
      exact List.getElem?_append_left (by exact hi)
    change ((observedGraph profile values rf co sc).event? id).bind Event.memory? = some operation at hm
    rw [hp] at hm
    exact reduced_write_cases id operation access hm hw
  · obtain ⟨event,he,hop⟩ : ∃ event,
        (observedGraph profile values rf co sc).event? id = some event ∧
        event.memory? = some operation := by
      simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
    change (observedExecution profile values).events[id]? = some event at he
    rw [actual_observed_events,List.getElem?_append_right (by change 13 ≤ id; omega)] at he
    have hm := List.mem_of_getElem? he
    obtain ⟨site,_,rfl⟩ := List.mem_map.mp hm
    simp only [observerEvent,Event.memory?] at hop
    cases hop
    cases hw


theorem raw_read_is_global (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte)
    (he : event ∈ reducedGraph.events) (hm : event.memory? = some operation)
    (hr : operation.read = some access) : access.footprint.space = .global 0 := by
  simp only [reducedGraph,rawEvents,afterWait,afterTma,afterArrive,afterInit,state,
    MachineState.initial,MachineState.advance,MachineState.write,tma2DEvents,zeroData,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Event.memory?,controlEvent,descriptorEvent] at hm
  all_goals cases hm
  all_goals cases hr
  rfl

theorem actual_read_is_global (profile : MachineProfile) (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (hr : (observedGraph profile values rf co sc).toByteGraph.reads id byte value) :
    byte.allocation = 0 := by
  obtain ⟨operation,hm,access,hr,hphysical⟩ := hr
  change (observedGraph profile values rf co sc).memory? id = some operation at hm
  change access.atPhysical memory.layout byte value at hphysical
  obtain ⟨event,he,hop⟩ : ∃ event,
      (observedGraph profile values rf co sc).event? id = some event ∧
      event.memory? = some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  have hmem := List.mem_of_getElem? he
  change event ∈ (observedExecution profile values).events at hmem
  rw [actual_observed_events] at hmem
  have hs : access.footprint.space = .global 0 := by
    rcases List.mem_append.mp hmem with hraw | hobs
    · exact raw_read_is_global event operation access hraw hop hr
    · obtain ⟨site,hsite,rfl⟩ := List.mem_map.mp hobs
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hsite
      simp only [observerEvent,Event.memory?] at hop
      cases hop
      cases hr
      rfl
  obtain ⟨⟨space,offset⟩,hv,hl⟩ := hphysical
  have hc : access.footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hspace : space = .global 0 := hc.1.trans hs
  subst space
  simp only [memory] at hl
  split at hl
  · cases hl
    rfl
  · cases hl


theorem zero_access_bounds (access : MemoryAccess SymbolicByte)
    (ha : access = zero0 ∨ access = zero8) (byte : PhysicalByte) (value : SymbolicByte)
    (h : access.atPhysical memory.layout byte value) :
    access.footprint.base.toNat ≤ byte.offset ∧
      byte.offset < access.footprint.base.toNat + access.footprint.size := by
  rcases h with ⟨⟨space,offset⟩,hv,hl⟩
  have hc : access.footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hs : space = .shared thread.cta := by
    rcases ha with rfl | rfl <;> exact hc.1
  subst space
  simp only [memory] at hl
  split at hl
  · cases hl
    exact hc.2
  · cases hl

theorem actual_writes_unique_per_byte (profile : MachineProfile) (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (a b : SymbolicByte)
    (hx : (observedGraph profile values rf co sc).toByteGraph.writes x byte a)
    (hy : (observedGraph profile values rf co sc).toByteGraph.writes y byte b) : x = y := by
  obtain ⟨opx,hmx,ax,hwx,hpx⟩ := hx
  obtain ⟨opy,hmy,ay,hwy,hpy⟩ := hy
  have hcasesX := actual_observed_write_cases profile values rf co sc x opx ax hmx hwx
  have hcasesY := actual_observed_write_cases profile values rf co sc y opy ay hmy hwy
  have hboundsX := zero_access_bounds ax (hcasesX.imp And.right And.right) byte a hpx
  have hboundsY := zero_access_bounds ay (hcasesY.imp And.right And.right) byte b hpy
  rcases hcasesX with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hcasesY with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | rfl | (norm_num [zero0,zero8] at hboundsX hboundsY; omega)

theorem generated_no_conflicts (profile : MachineProfile) (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) :
    ¬ (observedGraph profile values rf co sc).toByteGraph.conflictAt byte x y := by
  rintro ⟨hne,_,(⟨⟨a,hx⟩,(⟨b,hy⟩ | ⟨b,hy⟩)⟩ | ⟨⟨a,hx⟩,⟨b,hy⟩⟩)⟩
  · exact observed_no_global_writes profile values rf co sc x byte a
      (actual_read_is_global profile values rf co sc y byte b hy) hx
  · exact hne (actual_writes_unique_per_byte profile values rf co sc x y byte a b hx hy)
  · exact observed_no_global_writes profile values rf co sc y byte b
      (actual_read_is_global profile values rf co sc x byte a hx) hy

theorem generated_no_mixed_size_race (profile : MachineProfile)
    (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (observedGraph profile values rf co sc).toByteGraph.noMixedSizeRace po cause := by
  rintro x y ⟨byte,hconflict,_,_,_⟩
  exact False.elim (generated_no_conflicts profile values rf co sc byte x y hconflict)


theorem actual_observed_frame_from_memory_axioms (profile : MachineProfile)
    (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (memoryLaws : (observedGraph profile values rf co sc).toByteGraph.MemoryAxioms po cause) :
    (observedExecution profile values).observe = initialBytes := by
  have hm := memoryLaws (generated_no_mixed_size_race profile values rf co sc po cause)
  exact actual_observed_global_frame profile values rf co sc po cause hm.sources hm.values

theorem actual_component_frame (profile : MachineProfile)
    (values : PhysicalByte → SymbolicByte)
    (consistent : ComponentConsistent (observedExecution profile values)) :
    (observedExecution profile values).observe = initialBytes := by
  obtain ⟨w,hw⟩ := consistent
  exact actual_observed_frame_from_memory_axioms profile values w.rf w.co w.sc
    (w.graph (observedExecution profile values)).po
    (w.cause (observedExecution profile values)) hw.memory

theorem incorrect_descriptor_observation_is_excluded (profile : MachineProfile)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    ¬ (observedGraph profile (fun _ => .bits 99) rf co sc).toByteGraph.MemoryAxioms po cause := by
  intro hm
  have h := globals_preserved_from_memory_laws profile (fun _ => .bits 99) rf co sc po cause
    (hm (generated_no_mixed_size_race profile _ rf co sc po cause)).sources
    (hm (generated_no_mixed_size_race profile _ rf co sc po cause)).values
    ⟨0,0⟩ (by
      rw [observationSites,List.map_map]
      exact List.mem_map.mpr ⟨⟨0,by decide⟩,by simp,rfl⟩)
  simp [initialBytes] at h

#print axioms actual_component_frame
#print axioms incorrect_descriptor_observation_is_excluded

end PTX.Tests.TmaDataExecution
