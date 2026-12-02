import Common.PTX

/- Actual finite-allocation TMA execution, object completion protocols and
an explicit joint CandidateConstraints witness with all global observers.
The original graph still has false rf/co for object-protocol checks only;
memoryWitnessGraph uses actual initialRF/initialCO and satisfies the implemented
component assembly. Final paper Consistent, source/ABI admission, hardware
correspondence and application migration remain outstanding. -/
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



theorem descriptor_reads_initial (byte : PhysicalByte) (value : SymbolicByte)
    (hr : descriptorAccess.atPhysical memory.layout byte value) :
    initialBytes byte = value := by
  obtain ⟨⟨space,offset⟩,hv,hl⟩ := hr
  have hc : descriptorAccess.footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hs : space = .global 0 := hc.1
  subst space
  have hb : 256 ≤ offset.toNat ∧ offset.toNat < 384 := hc.2
  have heq : byte = ⟨0,offset.toNat-256⟩ := by
    simpa [memory,hb] using hl.symm
  subst byte
  unfold MemoryAccess.atAddress at hv
  rw [dite_eq_left hc] at hv
  have hv := Option.some.inj hv
  rw [← hv]
  simp [initialBytes,descriptorAccess,show offset.toNat-256 < 128 by omega]

theorem singleton_observer_value (site : GlobalObservationSite)
    (hs : site ∈ observationSites) (byte : PhysicalByte) (value : SymbolicByte)
    (hr : (MemoryAccess.mk (singletonFootprint site.address)
      (fun _ => initialBytes site.physical)).atPhysical memory.layout byte value) :
    initialBytes byte = value := by
  obtain ⟨address,hv,hl⟩ := hr
  have hc : (singletonFootprint site.address).contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have ho : address.offset = site.address.offset := by
    apply BitVec.eq_of_toNat_eq
    have hn := hc.2
    dsimp [singletonFootprint] at hn
    omega
  have heq : address = site.address := by
    have hspace := hc.1
    cases address
    cases ha : site.address
    simp_all [singletonFootprint]
  subst address
  have hsite := observationDomain.resolved site hs
  have heq := Option.some.inj (hl.symm.trans hsite)
  subst byte
  simp [MemoryAccess.atAddress,hc] at hv
  exact hv


theorem raw_read_is_descriptor (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (he : event ∈ reducedGraph.events) (hm : event.memory? = some operation)
    (hr : operation.read = some access) : access = descriptorAccess := by
  simp only [reducedGraph,rawEvents,afterWait,afterTma,afterArrive,afterInit,state,
    MachineState.initial,MachineState.advance,MachineState.write,tma2DEvents,zeroData,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Event.memory?,controlEvent,descriptorEvent] at hm
  all_goals cases hm
  all_goals cases hr
  rfl

theorem actual_initial_read_values (profile : MachineProfile)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (hr : (observedGraph profile initialBytes rf co sc).toByteGraph.reads id byte value) :
    initialBytes byte = value := by
  obtain ⟨operation,hm,access,hr,hphysical⟩ := hr
  change (observedGraph profile initialBytes rf co sc).memory? id = some operation at hm
  change access.atPhysical memory.layout byte value at hphysical
  obtain ⟨event,he,hop⟩ : ∃ event,
      (observedGraph profile initialBytes rf co sc).event? id = some event ∧
      event.memory? = some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  have hmem := List.mem_of_getElem? he
  change event ∈ (observedExecution profile initialBytes).events at hmem
  rw [actual_observed_events] at hmem
  rcases List.mem_append.mp hmem with hraw | hobs
  · have ha := raw_read_is_descriptor event operation access hraw hop hr
    subst access
    exact descriptor_reads_initial byte value hphysical
  · obtain ⟨site,hs,rfl⟩ := List.mem_map.mp hobs
    simp only [observerEvent,Event.memory?] at hop
    cases hop
    cases hr
    exact singleton_observer_value site hs byte value hphysical

/- Explicit relation witness derived from actual read/write endpoints. It
satisfies the implemented common memory axioms for the actual computed cause;
other CandidateConstraints fields still require their own assembly proofs. -/
noncomputable def initialRF (profile : MachineProfile) (byte : PhysicalByte)
    (source : WriteSource) (read : Nat) : Prop :=
  source = .initial ∧
    (observedGraph profile initialBytes (fun _ _ _ => False) (fun _ _ _ => False)
      (fun _ _ => False)).toByteGraph.readsByte read byte

noncomputable def initialCO (profile : MachineProfile) (byte : PhysicalByte)
    (source target : WriteSource) : Prop :=
  source = .initial ∧ ∃ write value, target = .event write ∧
    (observedGraph profile initialBytes (fun _ _ _ => False) (fun _ _ _ => False)
      (fun _ _ => False)).toByteGraph.writes write byte value

noncomputable def memoryWitnessGraph (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  observedGraph profile initialBytes (initialRF profile) (initialCO profile) (fun _ _ => False)

theorem initial_rf_endpoints (profile : MachineProfile) :
    (memoryWitnessGraph profile).rfEndpoints := by
  rintro byte source read ⟨rfl,hr⟩
  exact ⟨hr,initialBytes byte,rfl⟩

theorem initial_co_endpoints (profile : MachineProfile) :
    (memoryWitnessGraph profile).coEndpoints := by
  rintro byte source target ⟨rfl,write,value,rfl,hw⟩
  exact ⟨⟨initialBytes byte,rfl⟩,value,hw⟩

theorem initial_read_source_law (profile : MachineProfile)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (memoryWitnessGraph profile).toByteGraph.ReadSourceLaw po cause := by
  intro read byte hr _
  refine ⟨.initial,⟨initialBytes byte,rfl⟩,⟨rfl,hr⟩,?_⟩
  intro source hs
  exact hs.1

theorem initial_value_agreement (profile : MachineProfile)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (memoryWitnessGraph profile).toByteGraph.ValueAgreement po cause := by
  rintro read byte source value hr _ ⟨rfl,_⟩
  exact actual_initial_read_values profile (initialRF profile) (initialCO profile)
    (fun _ _ => False) read byte value hr

theorem initial_coherence_structure (profile : MachineProfile) :
    (memoryWitnessGraph profile).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro byte source ⟨rfl,write,value,h,_⟩
    cases h
  · rintro byte x y z ⟨rfl,write,value,rfl,_⟩ ⟨h,_⟩
    cases h
  · exact initial_co_endpoints profile
  · intro byte write value hw
    exact ⟨rfl,write,value,rfl,hw⟩


theorem initial_no_communication (profile : MachineProfile) (x y : Nat) :
    ¬ (memoryWitnessGraph profile).toByteGraph.communication x y := by
  rintro ⟨byte,hrf | hco | ⟨source,hrf,hco⟩⟩
  · cases hrf.1
  · cases hco.1
  · obtain ⟨rfl,hr⟩ := hrf
    obtain ⟨_,write,value,heq,hw⟩ := hco
    cases heq
    obtain ⟨readValue,hr⟩ := hr
    exact observed_no_global_writes profile initialBytes (fun _ _ _ => False)
      (fun _ _ _ => False) (fun _ _ => False) y byte value
      (actual_read_is_global profile initialBytes (fun _ _ _ => False)
        (fun _ _ _ => False) (fun _ _ => False) x byte readValue hr) hw

theorem initial_sc_per_location (profile : MachineProfile) :
    (memoryWitnessGraph profile).toByteGraph.SCPerLocation (memoryWitnessGraph profile).po := by
  intro slice _ id hpath
  apply (memoryWitnessGraph profile).po_acyclic id
  apply Rel.tc_mono (s := (memoryWitnessGraph profile).po) _ hpath
  rintro x y ⟨_,hpo | ⟨_,hcomm⟩,_⟩
  · exact hpo
  · exact False.elim (initial_no_communication profile x y hcomm)

theorem initial_memory_axioms (profile : MachineProfile)
    (cause : PhysicalByte → Rel Nat)
    (noSelfWriteCause : ∀ byte write value,
      (memoryWitnessGraph profile).toByteGraph.writes write byte value → ¬ cause byte write write) :
    (memoryWitnessGraph profile).toByteGraph.MemoryAxioms (memoryWitnessGraph profile).po cause := by
  intro _
  refine ⟨initial_read_source_law profile _ cause,initial_value_agreement profile _ cause,
    initial_coherence_structure profile,?_,?_,?_,?_,?_,initial_sc_per_location profile,?_,?_⟩
  · intro byte x y a b hne hx hy _
    exact False.elim (hne (actual_writes_unique_per_byte profile initialBytes
      (initialRF profile) (initialCO profile) (fun _ _ => False) x y byte a b hx hy))
  · rintro byte x y ⟨hconflict,_,_,_⟩
    exact False.elim (generated_no_conflicts profile initialBytes (initialRF profile)
      (initialCO profile) (fun _ _ => False) byte x y hconflict)
  · intro x y byte a b hx hy hcause
    have heq := actual_writes_unique_per_byte profile initialBytes (initialRF profile)
      (initialCO profile) (fun _ _ => False) x y byte a b hx hy
    subst y
    exact False.elim (noSelfWriteCause byte x a hx hcause)
  · intro read write byte other source _ _ _ hrf
    cases hrf.1
  · intro atom write byte other source _ _ _ _ hco
    cases hco.1
  · intro read write byte _ _ _ hrf
    cases hrf.1
  · intro write read byte source value hw ⟨readValue,hr⟩ _ _ _
    exact observed_no_global_writes profile initialBytes (initialRF profile)
      (initialCO profile) (fun _ _ => False) write byte value
      (actual_read_is_global profile initialBytes (initialRF profile)
        (initialCO profile) (fun _ _ => False) read byte readValue hr) hw

#print axioms initial_memory_axioms


def fixtureKind : EventKind SymbolicByte → Prop
  | .memory _ | .mbarrier _ | .asyncIssue _ | .threadStart | .threadExit | .boundary _ => True
  | _ => False

theorem actual_event_partition (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (memoryWitnessGraph profile).event? id = some event) :
    (id < 13 ∧ reducedGraph.event? id = some event) ∨
      (13 ≤ id ∧ ∃ site ∈ observationSites,
        event = observerEvent geometry.launch site (initialBytes site.physical)) := by
  change (observedExecution profile initialBytes).events[id]? = some event at he
  rw [actual_observed_events] at he
  by_cases hi : id < 13
  · exact Or.inl ⟨hi,by rwa [List.getElem?_append_left (by exact hi)] at he⟩
  · rw [List.getElem?_append_right (by change 13 ≤ id; omega)] at he
    obtain ⟨site,hs,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? he)
    exact Or.inr ⟨by omega,site,hs,rfl⟩

theorem actual_kind_inventory (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (memoryWitnessGraph profile).event? id = some event) : fixtureKind event.kind := by
  rcases actual_event_partition profile id event he with ⟨hi,hraw⟩ | ⟨_,site,_,rfl⟩
  · have hmem := List.mem_of_getElem? hraw
    simp only [reducedGraph,rawEvents,afterWait,afterTma,afterArrive,afterInit,state,
      MachineState.initial,MachineState.advance,MachineState.write,tma2DEvents,zeroData,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals trivial
  · trivial

theorem initial_no_observation (profile : MachineProfile) (x y : Nat) :
    ¬ (memoryWitnessGraph profile).toByteGraph.Observation (memoryWitnessGraph profile).po x y := by
  intro h
  induction h with
  | direct _ hr =>
    obtain ⟨byte,hr⟩ := hr
    cases hr.1
  | throughRMW _ _ _ ih _ => exact ih

theorem no_async_wait (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).asyncWait? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.asyncWait?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.asyncWait?,fixtureKind]

theorem no_proxy_fence_event (profile : MachineProfile) (id : Nat)
    (event : Event SymbolicByte) (fence : ProxyFence)
    (he : (memoryWitnessGraph profile).event? id = some event) :
    event.kind ≠ .proxyFence fence := by
  have hk := actual_kind_inventory profile id event he
  intro h
  simp [h,fixtureKind] at hk

theorem no_alias_fence_event (profile : MachineProfile) (id : Nat)
    (event : Event SymbolicByte) (he : (memoryWitnessGraph profile).event? id = some event) :
    event.kind ≠ .aliasFence := by
  have hk := actual_kind_inventory profile id event he
  intro h
  simp [h,fixtureKind] at hk

theorem actual_prefix_event (profile : MachineProfile) (id : Nat) (hi : id < 13) :
    (memoryWitnessGraph profile).event? id = reducedGraph.event? id := by
  change (observedExecution profile initialBytes).events[id]? = reducedGraph.events[id]?
  rw [actual_observed_events]
  exact List.getElem?_append_left (by exact hi)


def ordinalShape (id : Nat) (event : Event SymbolicByte) : Prop :=
  match event.origin with
  | .observer _ _ => 13 ≤ id
  | .asynchronous _ _ _ _ => 6 ≤ id ∧ id ≤ 9
  | .program _ => match event.kind with
    | .threadStart => id = 1
    | .threadExit => id = 11
    | _ => True
  | .boundary _ => match event.kind with
    | .boundary .kernelStart => id = 0
    | .boundary .kernelEnd => id = 12
    | _ => False

theorem actual_event_ordinals (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (memoryWitnessGraph profile).event? id = some event) : ordinalShape id event := by
  rcases actual_event_partition profile id event he with ⟨hi,hraw⟩ | ⟨hi,site,_,rfl⟩
  · rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))))))))
    all_goals try omega
    all_goals
      simp only [ExecutionGraph.event?,reducedGraph,rawEvents,afterWait,afterTma,afterArrive,afterInit,
        state,MachineState.initial,MachineState.advance,MachineState.write,tma2DEvents,zeroData,
        descriptorEvent,controlEvent,List.getElem?_append,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals norm_num [ordinalShape]
  · exact hi

theorem actual_completion_sw_forward (profile : MachineProfile) (x y : Nat)
    (h : (memoryWitnessGraph profile).completionSW x y) : x < y := by
  rcases h with ⟨a,b,p,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨a,b,launch,address,hx,hy,ho,hk,hbo,_⟩ |
    ⟨a,b,p,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨a,b,thread,instruction,agent,slot,launch,hx,hy,ho,hbo,hbk,_⟩
  all_goals
    have hxs := actual_event_ordinals profile x a hx
    have hys := actual_event_ordinals profile y b hy
    simp_all [ordinalShape]
  all_goals omega


theorem actual_program_ordinals (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (hp : (memoryWitnessGraph profile).programPoint id = some point) :
    point.phase = 0 ∧
      ((point.instruction = 0 ∧ id = 1) ∨ (point.instruction = 1 ∧ id = 2) ∨
       (point.instruction = 2 ∧ id = 3) ∨ (point.instruction = 3 ∧ (id = 4 ∨ id = 5)) ∨
       (point.instruction = 4 ∧ id = 10) ∨ (point.instruction = 5 ∧ id = 11)) := by
  obtain ⟨event,he,hp⟩ : ∃ event, (memoryWitnessGraph profile).event? id = some event ∧
      event.programPoint = some point := by
    simpa only [ExecutionGraph.programPoint,Option.bind_eq_some_iff] using hp
  rcases actual_event_partition profile id event he with ⟨hi,hraw⟩ | ⟨_,site,_,rfl⟩
  · rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))))))))
    all_goals try omega
    all_goals
      simp only [ExecutionGraph.event?,reducedGraph,rawEvents,afterWait,afterTma,afterArrive,afterInit,
        state,MachineState.initial,MachineState.advance,MachineState.write,tma2DEvents,zeroData,
        descriptorEvent,controlEvent,List.getElem?_append,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals simp only [Event.programPoint,EventOrigin.programPoint] at hp
    all_goals cases hp
    all_goals simp
  · cases hp

theorem actual_po_forward (profile : MachineProfile) (x y : Nat)
    (h : (memoryWitnessGraph profile).po x y) : x < y := by
  obtain ⟨p,q,hp,hq,hbefore⟩ := h
  obtain ⟨hphaseP,hp⟩ := actual_program_ordinals profile x p hp
  obtain ⟨hphaseQ,hq⟩ := actual_program_ordinals profile y q hq
  have hinst : p.instruction < q.instruction := by
    have hb := hbefore.2
    omega
  rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl | rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    rcases hq with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl | rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega


theorem control_projection_unchanged (profile : MachineProfile) {α : Type}
    (project : Event SymbolicByte → Option α)
    (ho : ∀ site ∈ observationSites,
      project (observerEvent geometry.launch site (initialBytes site.physical)) = none)
    (id : Nat) :
    ((memoryWitnessGraph profile).event? id).bind project = (reducedGraph.event? id).bind project := by
  by_cases hi : id < 13
  · rw [actual_prefix_event profile id hi]
  · have hr : reducedGraph.event? id = none := by
      simp only [ExecutionGraph.event?,List.getElem?_eq_none_iff]
      change 13 ≤ id
      omega
    rw [hr]
    cases he : (memoryWitnessGraph profile).event? id with
    | none => rfl
    | some event =>
      rcases actual_event_partition profile id event he with ⟨h,_⟩ | ⟨_,site,hs,rfl⟩
      · omega
      · exact ho site hs

theorem mbarrier_projection_unchanged (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).mbarrier? id = reducedGraph.mbarrier? id := by
  unfold ExecutionGraph.mbarrier?
  by_cases hi : id < 13
  · rw [actual_prefix_event profile id hi]
  · have hr : reducedGraph.event? id = none := by
      simp only [ExecutionGraph.event?,List.getElem?_eq_none_iff]
      change 13 ≤ id
      omega
    rw [hr]
    cases he : (memoryWitnessGraph profile).event? id with
    | none => rfl
    | some event =>
      rcases actual_event_partition profile id event he with ⟨h,_⟩ | ⟨_,site,_,rfl⟩
      · omega
      · rfl

theorem async_issue_projection_unchanged (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).asyncIssue? id = reducedGraph.asyncIssue? id := by
  unfold ExecutionGraph.asyncIssue?
  by_cases hi : id < 13
  · rw [actual_prefix_event profile id hi]
  · have hr : reducedGraph.event? id = none := by
      simp only [ExecutionGraph.event?,List.getElem?_eq_none_iff]
      change 13 ≤ id
      omega
    rw [hr]
    cases he : (memoryWitnessGraph profile).event? id with
    | none => rfl
    | some event =>
      rcases actual_event_partition profile id event he with ⟨h,_⟩ | ⟨_,site,_,rfl⟩
      · omega
      · rfl

theorem async_identity_projection_unchanged (profile : MachineProfile) (id : Nat) :
    ((memoryWitnessGraph profile).event? id).bind (fun e => e.origin.asyncIdentity?) =
      (reducedGraph.event? id).bind (fun e => e.origin.asyncIdentity?) :=
  control_projection_unchanged profile _ (by intro site hs; rfl) id

theorem actual_mbarrier_sw_forward (profile : MachineProfile) (x y : Nat)
    (h : (memoryWitnessGraph profile).mbarrierPhaseSW matching x y) : x < y := by
  obtain ⟨object,ai,wi,ar,wr,wait,state,hx,hy,hlt,_⟩ := h
  have hcx := control_history_positions object ai x hx
  have hcy := control_history_positions object wi y hy
  clear hx hy
  obtain ⟨rfl,hx⟩ := hcx
  have hy := hcy.2
  clear hcy
  rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem actual_async_issue_forward (profile : MachineProfile) (x y : Nat)
    (h : (memoryWitnessGraph profile).asyncIssueOrder x y) : x < y := by
  obtain ⟨⟨point,record,event,hi,he,hidentity⟩,_,_⟩ := h
  rw [async_issue_projection_unchanged] at hi
  have hkind := actual_event_ordinals profile y event he
  have hpoint := actual_async_issues x point record hi
  rcases hpoint with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    cases ho : event.origin <;>
      simp [ho,EventOrigin.asyncIdentity?,dataIssue,descriptorIssue] at hidentity
    simp [ordinalShape,ho] at hkind
    omega


theorem ordinary_sw_forward (profile : MachineProfile) (barriers : BarrierMatching) (x y : Nat)
    (h : (memoryWitnessGraph profile).ordinarySW barriers x y) : x < y := by
  rcases h with hsc | hbarrier | hrelease | hcompletion
  · cases hsc
  · obtain ⟨a,b,p,q,ua,ub,hx,hy,ho,hbo,hk,_⟩ := hbarrier
    have hc := actual_kind_inventory profile x a hx
    simp [hk,fixtureKind] at hc
  · obtain ⟨write,read,_,_,hobs,_⟩ := hrelease
    exact False.elim (initial_no_observation profile write read hobs)
  · exact actual_completion_sw_forward profile x y hcompletion

theorem no_copy_read_write_order (profile : MachineProfile) (x y : Nat) :
    ¬ (memoryWitnessGraph profile).copyReadWriteOrder x y := by
  rintro ⟨issue,point,record,readOperation,writeOperation,hi,hfamily,_⟩
  rw [async_issue_projection_unchanged] at hi
  rcases actual_async_issues issue point record hi with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    cases hfamily

theorem no_group_completion_order (profile : MachineProfile) (x y : Nat) :
    ¬ (memoryWitnessGraph profile).groupCompletionOrder x y := by
  rintro ⟨issue,point,waitRecord,operation,_,_,hw,_⟩
  rw [no_async_wait] at hw
  cases hw

theorem copy_aware_order_forward (profile : MachineProfile) (barriers : BarrierMatching) (x y : Nat)
    (h : (memoryWitnessGraph profile).copyAwareOrder barriers matching x y) : x < y := by
  rcases h with hordinary | hrelease | hmbarrier | hissue | hcopy | hgroup
  · exact ordinary_sw_forward profile barriers x y hordinary
  · obtain ⟨write,read,_,_,hobs,_⟩ := hrelease
    exact False.elim (initial_no_observation profile write read hobs)
  · exact actual_mbarrier_sw_forward profile x y hmbarrier
  · exact actual_async_issue_forward profile x y hissue
  · exact False.elim (no_copy_read_write_order profile x y hcopy)
  · exact False.elim (no_group_completion_order profile x y hgroup)

theorem copy_aware_base_forward (profile : MachineProfile) (barriers : BarrierMatching) (x y : Nat)
    (h : (memoryWitnessGraph profile).copyAwareBaseCausality barriers matching x y) : x < y := by
  induction h with
  | edge h =>
    rcases h with hpo | hcopy
    · exact actual_po_forward profile _ _ hpo
    · exact copy_aware_order_forward profile barriers _ _ hcopy
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hpo | hcopy
    · exact actual_po_forward profile _ _ hpo
    · exact copy_aware_order_forward profile barriers _ _ hcopy

theorem no_wgmma_proxy_fence_order (profile : MachineProfile) (x y : Nat) :
    ¬ (memoryWitnessGraph profile).wgmmaProxyFenceOrder x y := by
  rintro ⟨operation,event,fence,memory,access,_,he,hkind,_⟩
  exact no_proxy_fence_event profile x event fence he hkind

theorem actual_base_forward (profile : MachineProfile) (barriers : BarrierMatching) (x y : Nat)
    (h : (memoryWitnessGraph profile).wgmmaAwareBaseCausality barriers matching x y) : x < y := by
  induction h with
  | edge h =>
    rcases h with hcopy | hfence
    · exact copy_aware_base_forward profile barriers _ _ hcopy
    · exact False.elim (no_wgmma_proxy_fence_order profile _ _ hfence)
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hcopy | hfence
    · exact copy_aware_base_forward profile barriers _ _ hcopy
    · exact False.elim (no_wgmma_proxy_fence_order profile _ _ hfence)

#print axioms actual_base_forward


theorem no_wgmma_read (profile : MachineProfile) (operation read : Nat) :
    ¬ (memoryWitnessGraph profile).wgmmaReadOf operation read := by
  rintro ⟨issue,memory,⟨point,n,record,issuePoint,issueRecord,_,hi,_,_,_,hfamily⟩,_⟩
  rw [async_issue_projection_unchanged] at hi
  rcases actual_async_issues issue issuePoint issueRecord hi with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    cases hfamily

theorem no_source_proxy_bridge (profile : MachineProfile) (base : Rel Nat)
    (byte : PhysicalByte) (x fence : Nat) (proxy : Proxy) :
    ¬ (memoryWitnessGraph profile).sourceProxyBridge base byte x fence proxy := by
  rintro ⟨event,record,source,he,hkind,_⟩
  exact no_proxy_fence_event profile fence event record he hkind

theorem no_destination_proxy_bridge (profile : MachineProfile) (base : Rel Nat)
    (byte : PhysicalByte) (fence y : Nat) (proxy : Proxy) :
    ¬ (memoryWitnessGraph profile).destinationProxyBridge base byte fence y proxy := by
  rintro ⟨event,record,destination,he,hkind,_⟩
  exact no_proxy_fence_event profile fence event record he hkind

theorem async_has_no_self_proxy_base (profile : MachineProfile) (barriers : BarrierMatching)
    (byte : PhysicalByte) (write : Nat)
    (ha : (memoryWitnessGraph profile).memoryProxy write .async) :
    ¬ (memoryWitnessGraph profile).proxyPreservedBaseFor
      ((memoryWitnessGraph profile).wgmmaAwareBaseCausality barriers matching) byte write write := by
  rintro ((hbidirectional | hdirectional) | hcompletion)
  · obtain ⟨ax,ay,px,py,hx,hy,hpx,hpy,hpath⟩ := hbidirectional
    have hpx := (memoryWitnessGraph profile).memoryProxy_unique write px .async hpx ha
    have hpy := (memoryWitnessGraph profile).memoryProxy_unique write py .async hpy ha
    subst px; subst py
    rcases hpath with ⟨_,hgeneric,_⟩ | ⟨_,_,_,hb⟩ |
      ⟨_,fence,hf,_⟩ | ⟨hgeneric,_⟩ | ⟨fence,last,hf,_⟩
    · cases hgeneric
    · exact Nat.lt_irrefl write (actual_base_forward profile barriers write write hb)
    · exact no_source_proxy_bridge profile _ byte write fence .async hf
    · cases hgeneric
    · exact no_source_proxy_bridge profile _ byte write fence .async hf
  · obtain ⟨ax,ay,release,acquire,_,_,hgeneric,_⟩ := hdirectional
    have h := (memoryWitnessGraph profile).memoryProxy_unique write .generic .async hgeneric ha
    cases h
  · obtain ⟨ax,ay,px,py,first,finish,_,_,_,_,_,hbefore,hcomp,hafter⟩ := hcompletion
    have hleft : write ≤ first := by
      rcases hbefore with h | h
      · omega
      · exact Nat.le_of_lt (actual_base_forward profile barriers write first h)
    have hright : finish ≤ write := by
      rcases hafter with h | h
      · omega
      · exact Nat.le_of_lt (actual_base_forward profile barriers finish write h)
    have hmiddle := actual_completion_sw_forward profile first finish hcomp
    omega

theorem async_has_no_self_cause (profile : MachineProfile) (barriers : BarrierMatching)
    (byte : PhysicalByte) (write : Nat)
    (ha : (memoryWitnessGraph profile).memoryProxy write .async) :
    ¬ (memoryWitnessGraph profile).wgmmaAwareCause barriers matching byte write write := by
  rintro (hproxy | ⟨last,hobs,_⟩)
  · rcases hproxy with hbase | hbulk | hgroup | hcopy | hbulkWg | hcopyWg | hwg | hdesc
    · exact async_has_no_self_proxy_base profile barriers byte write ha hbase
    · obtain ⟨waitId,ax,ay,_,_,_,_,hg,_⟩ := hbulk
      have h := (memoryWitnessGraph profile).memoryProxy_unique write .generic .async hg ha
      cases h
    · obtain ⟨waitId,point,wait,ax,ay,_,_,_,_,_,_,hg,_⟩ := hgroup
      have h := (memoryWitnessGraph profile).memoryProxy_unique write .generic .async hg ha
      cases h
    · obtain ⟨waitId,ax,ay,_,_,_,hg,_⟩ := hcopy
      have h := (memoryWitnessGraph profile).memoryProxy_unique write .generic .async hg ha
      cases h
    · obtain ⟨waitId,operation,ax,ay,_,hr,_⟩ := hbulkWg
      exact no_wgmma_read profile operation write hr
    · obtain ⟨waitId,operation,fence,ax,ay,_,hr,_⟩ := hcopyWg
      exact no_wgmma_read profile operation write hr
    · obtain ⟨operation,waitId,point,wait,ax,ay,hr,_⟩ := hwg
      exact no_wgmma_read profile operation write hr
    · obtain ⟨waitId,ar,ad,_,_,_,hg,_⟩ := hdesc
      have h := (memoryWitnessGraph profile).memoryProxy_unique write .generic .async hg ha
      cases h
  · exact initial_no_observation profile write last hobs

theorem actual_write_proxy_async (profile : MachineProfile) (write : Nat)
    (byte : PhysicalByte) (value : SymbolicByte)
    (hw : (memoryWitnessGraph profile).toByteGraph.writes write byte value) :
    (memoryWitnessGraph profile).memoryProxy write .async := by
  obtain ⟨operation,hm,access,hs,hp⟩ := hw
  have hcases := actual_observed_write_cases profile initialBytes (initialRF profile)
    (initialCO profile) (fun _ _ => False) write operation access hm hs
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero0⟩,?_,rfl⟩
    change ((memoryWitnessGraph profile).event? 7).bind Event.memory? = _
    rw [actual_prefix_event profile 7 (by decide)]
    rfl
  · refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero8⟩,?_,rfl⟩
    change ((memoryWitnessGraph profile).event? 8).bind Event.memory? = _
    rw [actual_prefix_event profile 8 (by decide)]
    rfl

theorem actual_memory_axioms (profile : MachineProfile) (barriers : BarrierMatching) :
    (memoryWitnessGraph profile).toByteGraph.MemoryAxioms (memoryWitnessGraph profile).po
      ((memoryWitnessGraph profile).wgmmaAwareCause barriers matching) := by
  apply initial_memory_axioms profile
  intro byte write value hw
  exact async_has_no_self_cause profile barriers byte write
    (actual_write_proxy_async profile write byte value hw)

#print axioms actual_memory_axioms


theorem no_placement_read (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).placementRead? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.placementRead?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.placementRead?,fixtureKind]

theorem no_proxy_fence (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).proxyFence? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.proxyFence?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.proxyFence?,fixtureKind]

theorem no_barrier_arrival (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).barrierArrival? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.barrierArrival?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.barrierArrival?,Event.barrierArrival?,fixtureKind]

theorem no_barrier_return (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).barrierReturn? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.barrierReturn?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.barrierReturn?,Event.barrierReturn?,fixtureKind]

theorem no_shuffle (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).shuffle? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.shuffle?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.shuffle?,Event.shuffle?,fixtureKind]

theorem no_mma (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).mma16816? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.mma16816?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.mma16816?,fixtureKind]

theorem no_ldmatrix (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).ldMatrix? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.ldMatrix?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.ldMatrix?,fixtureKind]

theorem no_wgmma_issue (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).wgmmaIssue? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.wgmmaIssue?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.wgmmaIssue?,fixtureKind]

theorem no_wgmma_control (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).wgmmaControl? id = none := by
  cases he : (memoryWitnessGraph profile).event? id with
  | none => simp [ExecutionGraph.wgmmaControl?,he]
  | some event =>
    have hk := actual_kind_inventory profile id event he
    cases event with
    | mk origin kind =>
      cases origin <;> cases kind <;>
        simp_all [ExecutionGraph.wgmmaControl?,fixtureKind]


theorem actual_ownership (profile : MachineProfile) :
    (memoryWitnessGraph profile).eventOwnership := by
  intro id event he operation hm
  rcases actual_event_partition profile id event he with ⟨_,hraw⟩ | ⟨_,site,_,rfl⟩
  · have hmem := List.mem_of_getElem? hraw
    simp only [reducedGraph,rawEvents,afterWait,afterTma,afterArrive,afterInit,state,
      MachineState.initial,MachineState.advance,MachineState.write,tma2DEvents,zeroData,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Event.memory?,controlEvent,descriptorEvent] at hm
    all_goals cases hm
    all_goals rfl
  · cases hm
    rfl

theorem actual_program_point_identity (profile : MachineProfile) :
    (memoryWitnessGraph profile).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  change ((observedExecution profile initialBytes).events.filterMap Event.programPoint).Nodup
  rw [actual_observed_events,List.filterMap_append]
  have ho : (observationSites.map (fun site =>
      observerEvent geometry.launch site (initialBytes site.physical))).filterMap Event.programPoint = [] := by
    simp [List.filterMap_map,Function.comp_def,observerEvent,Event.programPoint,EventOrigin.programPoint]
  rw [ho,List.append_nil]
  decide


theorem program_projection_unchanged (profile : MachineProfile) (id : Nat) :
    (memoryWitnessGraph profile).programPoint id = reducedGraph.programPoint id :=
  control_projection_unchanged profile Event.programPoint (by intro site hs; rfl) id

theorem po_projection_unchanged (profile : MachineProfile) (x y : Nat) :
    (memoryWitnessGraph profile).po x y ↔ reducedGraph.po x y := by
  simp only [ExecutionGraph.po,program_projection_unchanged]

theorem actual_mbarrier_protocol (profile : MachineProfile) :
    (memoryWitnessGraph profile).MBarrierProtocol matching := by
  have h := generated_control_protocol
  constructor
  · exact h.uniqueHistory
  · intro id record hr
    rw [mbarrier_projection_unchanged] at hr
    exact h.covers id record hr
  · intro object index id hp
    obtain ⟨record,hr,hl,hq⟩ := h.entries object index id hp
    exact ⟨record,by rwa [mbarrier_projection_unchanged],hl,hq⟩
  · exact h.initial
  · intro object index id record hp hr
    rw [mbarrier_projection_unchanged] at hr
    exact h.transition object index id record hp hr
  · intro object i j a b ha hb hpo
    exact h.programOrder object i j a b ha hb ((po_projection_unchanged profile a b).mp hpo)
  · intro object index id record wait token hp hr hop ht
    rw [mbarrier_projection_unchanged] at hr
    obtain ⟨arrivalIndex,arrival,arrivalRecord,count,drop,tx,noComplete,state,
      hbefore,hpos,har,hao,hs,hepoch,hphase⟩ := h.tokenOrigin object index id record wait token hp hr hop ht
    exact ⟨arrivalIndex,arrival,arrivalRecord,count,drop,tx,noComplete,state,hbefore,hpos,
      by rwa [mbarrier_projection_unchanged],hao,hs,hepoch,hphase⟩
  · intro object index id record count drop tx noComplete token state hp hr hop hs hpositive
    rw [mbarrier_projection_unchanged] at hr
    obtain ⟨wi,waitId,waitRecord,wait,waitState,hbefore,hpos,hwr,hwo,htrue,hobserves,hws,hepoch⟩ :=
      h.primaryReuseWait object index id record count drop tx noComplete token state hp hr hop hs hpositive
    exact ⟨wi,waitId,waitRecord,wait,waitState,hbefore,hpos,
      by rwa [mbarrier_projection_unchanged],hwo,htrue,hobserves,hws,hepoch⟩

theorem actual_mbarrier_serialization (profile : MachineProfile) (barriers : BarrierMatching) :
    ExecutionGraph.mbarrierCausalityCompatible matching
      ((memoryWitnessGraph profile).wgmmaAwareBaseCausality barriers matching) := by
  intro object i j a b ha hb hbase
  have hlt := actual_base_forward profile barriers a b hbase
  have hca := control_history_positions object i a ha
  have hcb := control_history_positions object j b hb
  clear ha hb
  obtain ⟨rfl,ha⟩ := hca
  have hb := hcb.2
  clear hcb
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem async_effect_projection_unchanged (profile : MachineProfile) (issue effect : Nat) :
    (memoryWitnessGraph profile).asyncEffectOf issue effect ↔ reducedGraph.asyncEffectOf issue effect := by
  constructor
  · rintro ⟨point,record,event,hi,he,hid⟩
    rw [async_issue_projection_unchanged] at hi
    have h : ((memoryWitnessGraph profile).event? effect).bind (fun e => e.origin.asyncIdentity?) =
        some record.identity := by rw [he]; exact hid
    rw [async_identity_projection_unchanged] at h
    obtain ⟨event,he,hid⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨point,record,event,hi,he,hid⟩
  · rintro ⟨point,record,event,hi,he,hid⟩
    have hi' : (memoryWitnessGraph profile).asyncIssue? issue = some (point,record) := by
      rwa [async_issue_projection_unchanged]
    have h : (reducedGraph.event? effect).bind (fun e => e.origin.asyncIdentity?) =
        some record.identity := by rw [he]; exact hid
    rw [← async_identity_projection_unchanged profile] at h
    obtain ⟨event,he,hid⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨point,record,event,hi',he,hid⟩

theorem bulk_complete_tx_projection_unchanged (profile : MachineProfile) (issue complete : Nat) :
    (memoryWitnessGraph profile).bulkCompleteTxOf issue complete ↔
      reducedGraph.bulkCompleteTxOf issue complete := by
  simp only [ExecutionGraph.bulkCompleteTxOf,async_issue_projection_unchanged,
    async_effect_projection_unchanged,mbarrier_projection_unchanged]

theorem actual_bulk_completion_protocol (profile : MachineProfile) :
    (memoryWitnessGraph profile).BulkCompletionProtocol := by
  constructor
  · intro issue point record address bytes hi hc
    rw [async_issue_projection_unchanged] at hi
    obtain ⟨complete,hc⟩ := generated_bulk_completion_protocol.present issue point record address bytes hi hc
    exact ⟨complete,(bulk_complete_tx_projection_unchanged profile issue complete).mpr hc⟩
  · intro issue a b ha hb
    exact generated_bulk_completion_protocol.unique issue a b
      ((bulk_complete_tx_projection_unchanged profile issue a).mp ha)
      ((bulk_complete_tx_projection_unchanged profile issue b).mp hb)
  · intro id event record count he ha hk hop
    have hm : (memoryWitnessGraph profile).mbarrier? id = some record := by
      simp [ExecutionGraph.mbarrier?,he,hk]
    rw [mbarrier_projection_unchanged] at hm
    obtain ⟨rfl,rfl,rfl⟩ := only_actual_complete_tx id record count hm hop
    exact ⟨4,(bulk_complete_tx_projection_unchanged profile 4 9).mpr own_complete_tx⟩


theorem actual_async_origins (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (memoryWitnessGraph profile).event? id = some event)
    (ha : event.origin.asyncIdentity?.isSome) :
    (id = 6 ∧ event.origin = .asynchronous thread 3 1 0) ∨
    (id = 7 ∧ event.origin = .asynchronous thread 3 0 2) ∨
    (id = 8 ∧ event.origin = .asynchronous thread 3 0 4) ∨
    (id = 9 ∧ event.origin = .asynchronous thread 3 0 5) := by
  rcases actual_event_partition profile id event he with ⟨hi,hraw⟩ | ⟨_,site,_,rfl⟩
  · rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))))))))
    all_goals try omega
    all_goals
      simp only [ExecutionGraph.event?,reducedGraph,rawEvents,afterWait,afterTma,afterArrive,afterInit,
        state,MachineState.initial,MachineState.advance,MachineState.write,tma2DEvents,zeroData,
        descriptorEvent,controlEvent,List.getElem?_append,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals simp_all [EventOrigin.asyncIdentity?,tile,TensorMap2D.elements,
      TensorMap2D.rows]
  · cases ha

theorem actual_async_slots (profile : MachineProfile) :
    (memoryWitnessGraph profile).uniqueAsyncOrigins := by
  intro x y first last issuer instruction agent slot hx hy hoFirst hoLast
  have hfirst : first.origin.asyncIdentity?.isSome := by
    simp [hoFirst,EventOrigin.asyncIdentity?]
  have hlast : last.origin.asyncIdentity?.isSome := by
    simp [hoLast,EventOrigin.asyncIdentity?]
  have hx := actual_async_origins profile x first hx hfirst
  have hy := actual_async_origins profile y last hy hlast
  rcases hx with ⟨rfl,hoX⟩ | ⟨rfl,hoX⟩ | ⟨rfl,hoX⟩ | ⟨rfl,hoX⟩ <;>
    rcases hy with ⟨rfl,hoY⟩ | ⟨rfl,hoY⟩ | ⟨rfl,hoY⟩ | ⟨rfl,hoY⟩
  all_goals
    first
    | rfl
    | (have hfx := hoX.symm.trans hoFirst
       have hfy := hoY.symm.trans hoLast
       simp only [EventOrigin.asynchronous.injEq] at hfx hfy
       omega)

theorem actual_async_identity_rules (profile : MachineProfile) :
    (memoryWitnessGraph profile).AsyncIdentityRules := by
  constructor
  · intro id point record hi
    rw [async_issue_projection_unchanged] at hi
    rcases actual_async_issues id point record hi with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      exact ⟨rfl,rfl⟩
  · intro a b p q ra rb ha hb hid
    rw [async_issue_projection_unchanged] at ha hb
    rcases actual_async_issues a p ra ha with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rcases actual_async_issues b q rb hb with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp_all [dataIssue,descriptorIssue]
  · intro id event identity he hid
    have hsome : event.origin.asyncIdentity?.isSome := by rw [hid]; rfl
    rcases actual_async_origins profile id event he hsome with
      ⟨rfl,ho⟩ | ⟨rfl,ho⟩ | ⟨rfl,ho⟩ | ⟨rfl,ho⟩
    · refine ⟨5,⟨thread,3,1,0⟩,descriptorIssue,event,?_,he,?_⟩
      · rw [async_issue_projection_unchanged]; rfl
      · simp [ho,EventOrigin.asyncIdentity?,descriptorIssue]
    all_goals
      refine ⟨4,⟨thread,3,0,0⟩,dataIssue,event,?_,he,?_⟩
      · rw [async_issue_projection_unchanged]; rfl
      · simp [ho,EventOrigin.asyncIdentity?,dataIssue]

theorem actual_no_sc (profile : MachineProfile) (id : Nat) :
    ¬ (memoryWitnessGraph profile).isSC id := by
  rintro ⟨event,he,scope,hkind⟩
  have hk := actual_kind_inventory profile id event he
  simp [hkind,fixtureKind] at hk

theorem actual_sc_structure (profile : MachineProfile) :
    (memoryWitnessGraph profile).SCStructure := by
  refine ⟨?_,?_,?_⟩
  · intro id h
    exact Rel.tc_of_transitive (r := (memoryWitnessGraph profile).sc)
      (fun {_ _ _} h _ => False.elim h) h
  · intro x y h; cases h
  · intro x y _ hx _
    exact False.elim (actual_no_sc profile x hx)


theorem no_copy_mbarrier_family (profile : MachineProfile) (issue : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (increment : Bool)
    (hi : (memoryWitnessGraph profile).asyncIssue? issue = some (point,record)) :
    record.completion ≠ .copyMBarrier address increment := by
  rw [async_issue_projection_unchanged] at hi
  rcases actual_async_issues issue point record hi with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    intro h <;> cases h

theorem no_copy_mbarrier_arrival (profile : MachineProfile) (issue arrival : Nat) :
    ¬ (memoryWitnessGraph profile).copyMBarrierArrivalOf issue arrival := by
  rintro ⟨point,record,address,increment,control,hi,hfamily,_⟩
  exact no_copy_mbarrier_family profile issue point record address increment hi hfamily

theorem no_copy_mbarrier_reserve (profile : MachineProfile) (issue reserve : Nat) :
    ¬ (memoryWitnessGraph profile).copyMBarrierReserveOf issue reserve := by
  rintro ⟨point,record,address,event,reservePoint,control,hi,hfamily,_⟩
  exact no_copy_mbarrier_family profile issue point record address true hi hfamily

theorem actual_copy_mbarrier_protocol (profile : MachineProfile) :
    (memoryWitnessGraph profile).CopyMBarrierProtocol matching := by
  constructor
  · intro issue point record address increment hi hc
    exact False.elim (no_copy_mbarrier_family profile issue point record address increment hi hc)
  · intro issue a b ha _
    exact False.elim (no_copy_mbarrier_arrival profile issue a ha)
  · intro issue point record address hi hc
    exact False.elim (no_copy_mbarrier_family profile issue point record address true hi hc)
  · intro issue a b ha _
    exact False.elim (no_copy_mbarrier_reserve profile issue a ha)
  · intro issue reserve arrival hr _
    exact False.elim (no_copy_mbarrier_reserve profile issue reserve hr)
  · intro id event control count drop tx noComplete token he ha hk hop
    have hm : (memoryWitnessGraph profile).mbarrier? id = some control := by
      simp [ExecutionGraph.mbarrier?,he,hk]
    rw [mbarrier_projection_unchanged] at hm
    rcases actual_control_records id control hm with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases hop
    · have heq : (memoryWitnessGraph profile).event? 3 =
          some (controlEvent 2 .release arrival.operation) := by
        rw [actual_prefix_event profile 3 (by decide)]
        rfl
      have heq := Option.some.inj (he.symm.trans heq)
      subst event
      cases ha
    · cases hop
    · cases hop
  · intro id control count hm hop
    rw [mbarrier_projection_unchanged] at hm
    rcases actual_control_records id control hm with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hop

def candidateWitness (profile : MachineProfile) : ConsistencyWitness :=
  { rf := initialRF profile
    co := initialCO profile
    sc := fun _ _ => False
    barriers := ⟨fun _ => 0⟩
    mbarriers := matching
    shuffles := ⟨fun _ => 0⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

theorem actual_barrier_protocol (profile : MachineProfile) :
    (memoryWitnessGraph profile).FullCTABarrierRules geometry (candidateWitness profile).barriers := by
  constructor <;> intros <;> simp_all [no_barrier_arrival profile,no_barrier_return profile]

theorem actual_shuffle_protocol (profile : MachineProfile) :
    (memoryWitnessGraph profile).ShuffleRules geometry (candidateWitness profile).shuffles := by
  constructor <;> intros <;> simp_all [no_shuffle profile]

theorem actual_mma_protocol (profile : MachineProfile) :
    (memoryWitnessGraph profile).Mma16816Protocol geometry (candidateWitness profile).mma := by
  constructor <;> intros <;> simp_all [no_mma profile]

theorem actual_ldmatrix_protocol (profile : MachineProfile) :
    (memoryWitnessGraph profile).LdMatrixProtocol geometry (candidateWitness profile).ldMatrix := by
  constructor <;> intros <;> simp_all [no_ldmatrix profile]

theorem actual_wgmma_protocol (profile : MachineProfile) :
    (memoryWitnessGraph profile).WgmmaProtocol (execution profile) (candidateWitness profile).wgmma
      (candidateWitness profile).wgmmaControls
      ((candidateWitness profile).cause (observedExecution profile initialBytes)) := by
  constructor
  · constructor <;> intros <;> simp_all [no_wgmma_issue profile]
  · constructor <;> intros <;> simp_all [no_wgmma_control profile]
  · simp [ExecutionGraph.WgmmaResultRule,no_wgmma_issue profile]


theorem actual_all_candidate_constraints (profile : MachineProfile) :
    CandidateConstraints (observedExecution profile initialBytes) (candidateWitness profile) := by
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _ (no_placement_read profile)
      faultFree := ExecutionCandidate.complete_faultFree _ (actual_execution_complete profile)
      ownership := actual_ownership profile
      programPoints := actual_program_point_identity profile
      asyncIdentities := actual_async_identity_rules profile
      asyncSlots := actual_async_slots profile
      readsFromEndpoints := initial_rf_endpoints profile
      coherenceEndpoints := initial_co_endpoints profile
      scStructure := actual_sc_structure profile
      proxyFenceForms := ?_
      fullBarrierArrivals := ?_
      fullBarrierReturns := ?_
      barriers := actual_barrier_protocol profile
      mbarriers := actual_mbarrier_protocol profile
      mbarrierSerialization := actual_mbarrier_serialization profile (candidateWitness profile).barriers
      bulkCompletion := actual_bulk_completion_protocol profile
      copyMBarrierCompletion := actual_copy_mbarrier_protocol profile
      shuffles := actual_shuffle_protocol profile
      mma := actual_mma_protocol profile
      ldMatrix := actual_ldmatrix_protocol profile
      wgmma := actual_wgmma_protocol profile
      memory := actual_memory_axioms profile (candidateWitness profile).barriers }
  · intro id point fence h
    change (memoryWitnessGraph profile).proxyFence? id = some (point,fence) at h
    rw [no_proxy_fence] at h
    cases h
  · intro id point use h
    change (memoryWitnessGraph profile).barrierArrival? id = some (point,use) at h
    rw [no_barrier_arrival] at h
    cases h
  · intro id point use h
    change (memoryWitnessGraph profile).barrierReturn? id = some (point,use) at h
    rw [no_barrier_return] at h
    cases h

/- A constructive joint witness for the implemented component assembly, not
the final paper Consistent predicate, hardware correspondence or a migrated
application. Every allocated global descriptor byte is observed. -/
theorem generated_tma_complete_component_execution (profile : MachineProfile) :
    ∃ e : ObservedExecution (kernel profile),
      e.execution.Complete ∧ ComponentConsistent e :=
  ⟨observedExecution profile initialBytes,actual_execution_complete profile,
    candidateWitness profile,actual_all_candidate_constraints profile⟩

theorem actual_candidate_global_frame (profile : MachineProfile) :
    (observedExecution profile initialBytes).observe = initialBytes :=
  actual_component_frame profile initialBytes
    ⟨candidateWitness profile,actual_all_candidate_constraints profile⟩

#print axioms actual_all_candidate_constraints
#print axioms generated_tma_complete_component_execution


theorem prefix_memory_projection (profile : MachineProfile) (id : Nat) (hi : id < 13) :
    (memoryWitnessGraph profile).memory? id = reducedGraph.memory? id := by
  simp only [ExecutionGraph.memory?,actual_prefix_event profile id hi]

theorem actual_wait_observes_completed_phase (profile : MachineProfile) :
    (memoryWitnessGraph profile).observesBulkCompletion matching 4 10 := by
  simpa only [ExecutionGraph.observesBulkCompletion,bulk_complete_tx_projection_unchanged,
    mbarrier_projection_unchanged] using wait_observes_actual_completed_phase

theorem actual_completion_in_wait_scope (profile : MachineProfile) :
    (memoryWitnessGraph profile).strong 9 10 := by
  refine ⟨implicitCompleteEvent,acquireWaitEvent,?_,?_,?_⟩
  · rw [actual_prefix_event profile 9 (by decide)]; rfl
  · rw [actual_prefix_event profile 10 (by decide)]; rfl
  · exact ⟨Or.inr (Or.inr ⟨.cluster,.cta,rfl,rfl,rfl,rfl⟩),rfl⟩

theorem actual_acquired_data (profile : MachineProfile) (effect : Nat)
    (heffect : reducedGraph.asyncEffectOf 4 effect) (hsmall : effect < 13)
    (hmemory : (reducedGraph.memory? effect).isSome) :
    (memoryWitnessGraph profile).bulkAcquiringCompletion matching effect 10 := by
  refine ⟨4,waiting,(async_effect_projection_unchanged profile 4 effect).mpr heffect,?_,
    actual_wait_observes_completed_phase profile,?_,?_,rfl⟩
  · rwa [prefix_memory_projection profile effect hsmall]
  · exact ⟨9,(bulk_complete_tx_projection_unchanged profile 4 9).mpr own_complete_tx,
      actual_completion_in_wait_scope profile⟩
  · rw [mbarrier_projection_unchanged]; rfl

theorem actual_descriptor_read_pair (profile : MachineProfile) :
    (memoryWitnessGraph profile).tmaDescriptorReadOf 4 6 := by
  simpa only [ExecutionGraph.tmaDescriptorReadOf,async_issue_projection_unchanged,
    async_effect_projection_unchanged,prefix_memory_projection profile 6 (by decide)] using
    descriptor_pair_from_actual_tma

theorem actual_observed_data_and_descriptor_complete (profile : MachineProfile) :
    (memoryWitnessGraph profile).bulkAcquiringCompletion matching 7 10 ∧
    (memoryWitnessGraph profile).bulkAcquiringCompletion matching 8 10 ∧
    (memoryWitnessGraph profile).tmaDescriptorAcquiringCompletion matching 6 10 := by
  refine ⟨?_,?_,4,waiting,actual_descriptor_read_pair profile,
    actual_wait_observes_completed_phase profile,?_,?_,rfl⟩
  · apply actual_acquired_data profile 7 _ (by decide) (by rfl)
    exact ⟨⟨thread,3,0,0⟩,dataIssue,(zeroData 3)[0]'(by decide),rfl,rfl,rfl⟩
  · apply actual_acquired_data profile 8 _ (by decide) (by rfl)
    exact ⟨⟨thread,3,0,0⟩,dataIssue,(zeroData 3)[1]'(by decide),rfl,rfl,rfl⟩
  · exact ⟨9,(bulk_complete_tx_projection_unchanged profile 4 9).mpr own_complete_tx,
      actual_completion_in_wait_scope profile⟩
  · rw [mbarrier_projection_unchanged]; rfl

#print axioms actual_observed_data_and_descriptor_complete


end PTX.Tests.TmaDataExecution

/- Polling consumer variant: actual first-success candidate family, full
136-byte observation domain, and computed async-to-generic byte causality.
First-success output values are proved below from computed memory laws;
arbitrary-oracle/loop correctness and joint consumer consistency remain open. -/

namespace PTX.Tests.TmaConsumer
open PTX.Model PTX.Tests.TmaDataExecution

def memory : MemoryEnvironment :=
  { PTX.Tests.TmaDataExecution.memory with layout := fun a =>
    match a.space with
    | .global 0 => if a.offset.toNat < 8 then some ⟨2,a.offset.toNat⟩
        else PTX.Tests.TmaDataExecution.memory.layout a
    | _ => PTX.Tests.TmaDataExecution.memory.layout a }

def oracle (value : BitVec 64) : Oracle :=
  fun q => if q = 2 then .scalar (.bits 64 value) else sequenceOracle q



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

theorem actual_initialize (value : BitVec 64) :
    state.evalMBarrier geometry coord memory (oracle value) initializeSpec = .ok afterInit := by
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

theorem actual_arrive_expect_tx (value : BitVec 64) :
    afterInit.evalMBarrier geometry coord memory (oracle value) arriveSpec = .ok afterArrive := by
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

theorem zero_elements_exact (value : BitVec 64) (s : MachineState) :
    s.tma2DElements geometry coord memory (oracle value) spec tile (-2) 0 0 =
      .ok (s.query+1,zeroData s.instruction) := by
  have h0 := zero0_valid
  have h8 := zero8_valid
  dsimp [thread] at h0 h8
  simp [MachineState.tma2DElements,MachineState.tmaElementStep,List.foldlM_cons,List.foldlM_nil,
    List.range_succ,tile,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,
    TensorMap2D.sourceByte,TensorMap2D.sharedByte,swizzle16,Swizzle16Mode.sourceMask,
    spec,h0,h8,zeroData,pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_tma_after_arrival (value : BitVec 64) :
    afterArrive.evalTma2D geometry coord memory (oracle value) spec = .ok afterTma := by
  have he := zero_elements_exact value afterArrive
  dsimp [afterArrive,afterInit,state,MachineState.initial,MachineState.advance,spec,tile] at he
  have hb := barrier_access_valid
  have hd := descriptor_access_valid
  dsimp [thread,tile] at hb hd
  simp [MachineState.evalTma2D,MachineState.readTensorMap2D,oracle,sequenceOracle,
    afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
    spec,tile,TensorElementType.transportSupported,TensorElementType.bytes,TensorMap2D.valid,
    MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,MachineState.bits,
    MachineState.mbarrierAddress,MachineState.tensorMapRead,MBarrierInstruction.targetOwnerValid,
    barrierAccess,descriptorAccess,hb,hd,he,afterTma,descriptorEvent,barrierAddress,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_successful_wait (value : BitVec 64) :
    afterTma.evalMBarrier geometry coord memory (oracle value) waitSpec = .ok afterWait := by
  have hb := barrier_access_valid
  dsimp [thread] at hb
  simp [MachineState.evalMBarrier,waitSpec,pointer32,
    MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
    MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
    MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
    MachineState.pointerBits,MachineState.bits,MachineState.readOracle,
    oracle,sequenceOracle,afterWait,controlEvent,barrierAddress,
    afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
    barrierAccess,hb,pure,bind,Except.bind,Except.pure]
  rfl


def loadSpec : ScalarLoad :=
  ⟨.unsigned .w64,.sharedCTA,⟨.weak,none,.generic⟩,1,⟨.immediate (.bits 64 0),0⟩⟩
def storeSpec : ScalarStore :=
  ⟨.unsigned .w64,.global,⟨.weak,none,.generic⟩,.register 1,⟨.immediate (.bits 64 0),0⟩⟩
def readAccess (value : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,0,8,by decide,by decide⟩,integerBytes 8 value⟩
def outputFootprint : Footprint := ⟨.global 0,0,8,by decide,by decide⟩
def outputAccess (value : BitVec 64) : MemoryAccess SymbolicByte :=
  ⟨outputFootprint,integerBytes 8 value⟩

theorem read_access_valid (value : BitVec 64) :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨8,by decide,integerBytes 8 value⟩ 8 = .ok (readAccess value) := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  · decide
  · decide
  · decide
  · decide
  · exact (by decide : ∀ i : Fin 8,
      memory.addressing.resolve thread .sharedCTA (0+BitVec.ofNat 64 i.val) = some (zero0.footprint.byteAt i))
  · exact (by decide : ∀ i : Fin 8, (memory.layout (zero0.footprint.byteAt i)).isSome)

theorem output_access_valid (value : BitVec 64) :
    MachineState.makeMemoryAccess memory thread .global 0
      ⟨8,by decide,integerBytes 8 value⟩ 8 = .ok (outputAccess value) := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .global 0 _ 8 ⟨.global 0,0⟩
  · decide
  · decide
  · decide
  · decide
  · exact (by decide : ∀ i : Fin 8,
      memory.addressing.resolve thread .global (0+BitVec.ofNat 64 i.val) = some (outputFootprint.byteAt i))
  · exact (by decide : ∀ i : Fin 8, (memory.layout (outputFootprint.byteAt i)).isSome)

def loadEvent (value : BitVec 64) : Event SymbolicByte :=
  ⟨.program ⟨thread,6,0,0⟩,
    .memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (readAccess value),none⟩⟩
def storeEvent (value : BitVec 64) : Event SymbolicByte :=
  ⟨.program ⟨thread,7,0,0⟩,
    .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (outputAccess value)⟩⟩
def afterBranch : MachineState := afterWait.advance
def afterLoad (value : BitVec 64) : MachineState :=
  (({afterBranch with query := 3,events := afterWait.events++[loadEvent value]}).advance).write 1 (.bits 64 value)
def afterStore (value : BitVec 64) : MachineState :=
  {afterLoad value with events := (afterLoad value).events++[storeEvent value]}.advance

theorem actual_load (value : BitVec 64) :
    afterBranch.evalLoad geometry coord memory (oracle value) loadSpec = .ok (afterLoad value) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 value) =
      some ⟨8,by decide,integerBytes 8 value⟩ := rfl
  have ha := read_access_valid value
  dsimp [thread] at ha
  simp [MachineState.evalLoad,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.readOracle,MachineState.requireType,ScalarType.accepts,
    he,IntegerWidth.bits,
    ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,
    afterBranch,afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
    oracle,readAccess,ha,afterLoad,loadEvent,MachineState.emitMemory,MachineState.write,Except.mapError,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem actual_store (value : BitVec 64) :
    (afterLoad value).evalStore geometry coord memory storeSpec = .ok (afterStore value) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 value) =
      some ⟨8,by decide,integerBytes 8 value⟩ := rfl
  have ha := output_access_valid value
  dsimp [thread] at ha
  simp [MachineState.evalStore,storeSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.requireType,ScalarType.accepts,
    he,IntegerWidth.bits,
    ordinaryMemorySemanticsIn,ordinaryStoreWritable,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,
    afterLoad,afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
    MachineState.write,put,outputAccess,ha,afterStore,storeEvent,loadEvent,MachineState.emitMemory,
    pure,bind,Except.bind,Except.pure]
  rfl


def program : List Instruction :=
  [⟨none,.mbarrier initializeSpec⟩,⟨none,.mbarrier arriveSpec⟩,
   ⟨none,.tma2D spec⟩,⟨none,.mbarrier waitSpec⟩,
   ⟨some ⟨0,true⟩,.scalar (.branch 3)⟩,
   ⟨none,.load loadSpec⟩,⟨none,.store storeSpec⟩,⟨none,.scalar .exit⟩]



theorem run_one (profile : MachineProfile) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (oracle value) 1 = afterInit := by
  change state.step geometry coord profile memory (oracle value) ⟨none,.mbarrier initializeSpec⟩ = afterInit
  simp only [MachineState.step,MachineState.evalOpcode,actual_initialize value]
  rfl

theorem run_two (profile : MachineProfile) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (oracle value) 2 = afterArrive := by
  change MachineState.tick program geometry coord profile memory (oracle value)
    (MachineState.run program geometry coord profile memory (oracle value) 1) = afterArrive
  rw [run_one profile value]
  change afterInit.step geometry coord profile memory (oracle value) ⟨none,.mbarrier arriveSpec⟩ = afterArrive
  simp only [MachineState.step,MachineState.evalOpcode,actual_arrive_expect_tx value]
  rfl

theorem run_three (profile : MachineProfile) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (oracle value) 3 = afterTma := by
  change MachineState.tick program geometry coord profile memory (oracle value)
    (MachineState.run program geometry coord profile memory (oracle value) 2) = afterTma
  rw [run_two profile value]
  change afterArrive.step geometry coord profile memory (oracle value) ⟨none,.tma2D spec⟩ = afterTma
  simp only [MachineState.step,MachineState.evalOpcode,actual_tma_after_arrival value]
  rfl

theorem run_four (profile : MachineProfile) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (oracle value) 4 = afterWait := by
  change MachineState.tick program geometry coord profile memory (oracle value)
    (MachineState.run program geometry coord profile memory (oracle value) 3) = afterWait
  rw [run_three profile value]
  change afterTma.step geometry coord profile memory (oracle value) ⟨none,.mbarrier waitSpec⟩ = afterWait
  simp only [MachineState.step,MachineState.evalOpcode,actual_successful_wait value]
  rfl


theorem run_five (profile : MachineProfile) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (oracle value) 5 = afterBranch := by
  change MachineState.tick program geometry coord profile memory (oracle value)
    (MachineState.run program geometry coord profile memory (oracle value) 4) = afterBranch
  rw [run_four]
  change afterWait.step geometry coord profile memory (oracle value)
    ⟨some ⟨0,true⟩,.scalar (.branch 3)⟩ = afterBranch
  rfl

theorem run_six (profile : MachineProfile) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (oracle value) 6 = afterLoad value := by
  change MachineState.tick program geometry coord profile memory (oracle value)
    (MachineState.run program geometry coord profile memory (oracle value) 5) = afterLoad value
  rw [run_five]
  change (afterBranch).step geometry coord profile memory (oracle value) ⟨none,.load loadSpec⟩ = afterLoad value
  simp only [MachineState.step,MachineState.evalOpcode,actual_load value]
  rfl

theorem run_seven (profile : MachineProfile) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (oracle value) 7 = afterStore value := by
  change MachineState.tick program geometry coord profile memory (oracle value)
    (MachineState.run program geometry coord profile memory (oracle value) 6) = afterStore value
  rw [run_six]
  change (afterLoad value).step geometry coord profile memory (oracle value) ⟨none,.store storeSpec⟩ = afterStore value
  simp only [MachineState.step,MachineState.evalOpcode,actual_store value]
  rfl

theorem run_eight_exits (profile : MachineProfile) (value : BitVec 64) :
    (MachineState.run program geometry coord profile memory (oracle value) 8).status = .exited := by
  change (MachineState.tick program geometry coord profile memory (oracle value)
    (MachineState.run program geometry coord profile memory (oracle value) 7)).status = .exited
  rw [run_seven]
  change ((afterStore value).step geometry coord profile memory (oracle value) ⟨none,.scalar .exit⟩).status = .exited
  rfl

theorem run_eight_events (profile : MachineProfile) (value : BitVec 64) :
    (MachineState.run program geometry coord profile memory (oracle value) 8).events =
      (afterStore value).events++[⟨.program ⟨thread,8,0,0⟩,.threadExit⟩] := by
  change (MachineState.tick program geometry coord profile memory (oracle value)
    (MachineState.run program geometry coord profile memory (oracle value) 7)).events = _
  rw [run_seven]
  change ((afterStore value).step geometry coord profile memory (oracle value) ⟨none,.scalar .exit⟩).events = _
  rfl

def initialBytes (byte : PhysicalByte) : SymbolicByte :=
  if byte.allocation = 2 then .bits 99 else PTX.Tests.TmaDataExecution.initialBytes byte
def kernel (profile : MachineProfile) : KernelLaunch :=
  ⟨program,geometry,profile,memory,initialBytes⟩
def execution (profile : MachineProfile) (value : BitVec 64) : ExecutionCandidate (kernel profile) :=
  ⟨fun _ => oracle value,fun _ => 8⟩

theorem actual_complete (profile : MachineProfile) (value : BitVec 64) :
    (execution profile value).Complete := by
  intro t
  have ht := only_thread t
  subst t
  exact run_eight_exits profile value

def rawEvents (value : BitVec 64) : List (Event SymbolicByte) :=
  (afterStore value).events++[⟨.program ⟨thread,8,0,0⟩,.threadExit⟩]

theorem actual_thread_events (profile : MachineProfile) (value : BitVec 64) (t : ThreadCoord geometry) :
    (execution profile value).threadEvents t = rawEvents value := by
  have ht := only_thread t
  subst t
  exact run_eight_events profile value

theorem actual_execution_events (profile : MachineProfile) (value : BitVec 64) :
    (execution profile value).events = rawEvents value := by
  have ht : geometry.threadCoords = [coord] := rfl
  change geometry.threadCoords.flatMap (fun t : ThreadCoord geometry => (execution profile value).threadEvents t) = _
  rw [ht]
  simp [actual_thread_events]

#print axioms actual_complete


def outputSite (i : Fin 8) : GlobalObservationSite :=
  ⟨⟨.global 0,BitVec.ofNat 64 i.val⟩,⟨2,i.val⟩⟩
def observationSites : List GlobalObservationSite :=
  (List.finRange 8).map outputSite ++ PTX.Tests.TmaDataExecution.observationSites

theorem output_site_resolves (i : Fin 8) :
    memory.layout (outputSite i).address = some (outputSite i).physical := by
  have hi := i.isLt
  have hm : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
  simp [memory,outputSite,BitVec.toNat_ofNat,hm,hi]

theorem descriptor_site_resolves (i : Fin 128) :
    memory.layout (observationSite i).address = some (observationSite i).physical := by
  have hi := i.isLt
  have hm : (256+i.val) % 18446744073709551616 = 256+i.val := Nat.mod_eq_of_lt (by omega)
  have hsmall : ¬ 256+i.val < 8 := by omega
  have hvalid : 256 ≤ 256+i.val ∧ 256+i.val < 384 := by omega
  simp [memory,PTX.Tests.TmaDataExecution.memory,observationSite,BitVec.toNat_ofNat,
    hm,hsmall,hvalid]

theorem observation_sites_unique :
    (observationSites.map GlobalObservationSite.physical).Nodup := by
  rw [observationSites,List.map_append,List.nodup_append]
  refine ⟨?_,PTX.Tests.TmaDataExecution.observation_sites_unique,?_⟩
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
    change (2 : Nat) = 0 at h
    cases h

def observationDomain : GlobalObservationDomain memory.layout :=
  { sites := observationSites
    global := by
      intro site hs
      rcases List.mem_append.mp hs with hout | hdesc
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hout
        exact ⟨0,rfl⟩
      · exact PTX.Tests.TmaDataExecution.observationDomain.global site hdesc
    resolved := by
      intro site hs
      rcases List.mem_append.mp hs with hout | hdesc
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hout
        exact output_site_resolves i
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hdesc
        exact descriptor_site_resolves i
    unique := observation_sites_unique
    covers := by
      intro device offset physical h
      cases device with
      | succ d => simp [memory,PTX.Tests.TmaDataExecution.memory] at h
      | zero =>
        rw [observationSites,List.map_append]
        by_cases hi : offset.toNat < 8
        · have heq : physical = ⟨2,offset.toNat⟩ := by
            simpa [memory,hi] using h.symm
          subst physical
          apply List.mem_append_left
          rw [List.map_map]
          exact List.mem_map.mpr ⟨⟨offset.toNat,hi⟩,by simp,rfl⟩
        · apply List.mem_append_right
          apply PTX.Tests.TmaDataExecution.observationDomain.covers 0 offset physical
          simpa [memory,hi] using h }

def observedExecution (profile : MachineProfile) (value : BitVec 64)
    (values : PhysicalByte → SymbolicByte) : ObservedExecution (kernel profile) :=
  ⟨execution profile value,observationDomain,values⟩

def prefixEvents (value : BitVec 64) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩] ++ rawEvents value ++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]

theorem actual_observed_events (profile : MachineProfile) (value : BitVec 64)
    (values : PhysicalByte → SymbolicByte) :
    (observedExecution profile value values).events =
      prefixEvents value ++
        observationSites.map (fun site => observerEvent geometry.launch site (values site.physical)) := by
  simp only [ObservedExecution.events,ObservedExecution.observerEvents,observedExecution]
  rw [actual_execution_events]
  rfl

noncomputable def graph (profile : MachineProfile) (value : BitVec 64)
    (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ExecutionGraph SymbolicByte :=
  (observedExecution profile value values).toGraph rf co sc

#print axioms observation_sites_unique


section GraphFacts
variable (profile : MachineProfile) (value : BitVec 64) (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => graph profile value values rf co sc

theorem actual_prefix_event (id : Nat) (hi : id < 15) :
    (g).event? id = (prefixEvents value)[id]? := by
  change (observedExecution profile value values).events[id]? = (prefixEvents value)[id]?
  rw [actual_observed_events]
  exact List.getElem?_append_left (by exact hi)

theorem actual_data_issue :
    (g).asyncIssue? 4 = some (⟨thread,3,0,0⟩,dataIssue) := by
  unfold ExecutionGraph.asyncIssue?
  rw [actual_prefix_event profile value values rf co sc 4 (by decide)]
  rfl

theorem actual_complete_event :
    (g).event? 9 = some implicitCompleteEvent := by
  rw [actual_prefix_event profile value values rf co sc 9 (by decide)]
  rfl

theorem actual_wait_event :
    (g).event? 10 = some acquireWaitEvent := by
  rw [actual_prefix_event profile value values rf co sc 10 (by decide)]
  rfl

theorem actual_own_complete_tx : (g).bulkCompleteTxOf 4 9 := by
  have hi := actual_data_issue profile value values rf co sc
  have hc := actual_complete_event profile value values rf co sc
  refine ⟨⟨thread,3,0,0⟩,dataIssue,barrierAddress,16,completion,hi,rfl,
    ⟨⟨thread,3,0,0⟩,dataIssue,implicitCompleteEvent,hi,hc,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
  simp [ExecutionGraph.mbarrier?,hc,implicitCompleteEvent]

theorem actual_wait_observes : (g).observesBulkCompletion matching 4 10 := by
  refine ⟨9,barrierObject,2,3,completion,waiting,success,
    ⟨.v0,0,0,1,0,16,false,0⟩,actual_own_complete_tx profile value values rf co sc,
    rfl,rfl,by decide,?_,?_,rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · simp [ExecutionGraph.mbarrier?,actual_complete_event profile value values rf co sc,implicitCompleteEvent]
  · simp [ExecutionGraph.mbarrier?,actual_wait_event profile value values rf co sc,acquireWaitEvent,controlEvent,
      waiting,success]

theorem actual_completion_scope : (g).strong 9 10 := by
  exact ⟨implicitCompleteEvent,acquireWaitEvent,
    actual_complete_event profile value values rf co sc,actual_wait_event profile value values rf co sc,
    ⟨Or.inr (Or.inr ⟨.cluster,.cta,rfl,rfl,rfl,rfl⟩),rfl⟩⟩

theorem actual_zero0_acquired : (g).bulkAcquiringCompletion matching 7 10 := by
  have hi := actual_data_issue profile value values rf co sc
  have he : (g).event? 7 = some ((zeroData 3)[0]'(by decide)) := by
    rw [actual_prefix_event profile value values rf co sc 7 (by decide)]
    rfl
  refine ⟨4,waiting,
    ⟨⟨thread,3,0,0⟩,dataIssue,(zeroData 3)[0]'(by decide),hi,he,rfl⟩,?_,
    actual_wait_observes profile value values rf co sc,
    ⟨9,actual_own_complete_tx profile value values rf co sc,actual_completion_scope profile value values rf co sc⟩,
    ?_,rfl⟩
  · simp [ExecutionGraph.memory?,he,zeroData,Event.memory?]
  · simp [ExecutionGraph.mbarrier?,actual_wait_event profile value values rf co sc,acquireWaitEvent,
      controlEvent,waiting,success]

theorem wait_before_load : (g).po 10 11 := by
  refine ⟨⟨thread,4,0,0⟩,⟨thread,6,0,0⟩,?_,?_,rfl,Or.inl (by decide)⟩
  · simp [ExecutionGraph.programPoint,actual_wait_event profile value values rf co sc,
      acquireWaitEvent,controlEvent,Event.programPoint,EventOrigin.programPoint]
  · unfold ExecutionGraph.programPoint
    rw [actual_prefix_event profile value values rf co sc 11 (by decide)]
    rfl

theorem shared_zero_byte_resolves (i : Fin 8) :
    memory.layout (zero0.footprint.byteAt i) = some ⟨1,i.val⟩ := by
  have hi := i.isLt
  have hm : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by omega)
  simp [memory,PTX.Tests.TmaDataExecution.memory,zero0,Footprint.byteAt,BitVec.toNat_ofNat,hm]
  omega

theorem actual_zero0_to_load (barriers : BarrierMatching) (i : Fin 8) :
    (g).wgmmaAwareCause barriers matching ⟨1,i.val⟩ 7 11 := by
  let address := zero0.footprint.byteAt i
  have hwrite : (g).memory? 7 =
      some ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero0⟩ := by
    unfold ExecutionGraph.memory?
    rw [actual_prefix_event profile value values rf co sc 7 (by decide)]
    rfl
  have hread : (g).memory? 11 =
      some ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (readAccess value),none⟩ := by
    unfold ExecutionGraph.memory?
    rw [actual_prefix_event profile value values rf co sc 11 (by decide)]
    rfl
  have hlayout := shared_zero_byte_resolves i
  have hx : (g).accessesAddress 7 address ⟨1,i.val⟩ :=
    ⟨hlayout,_,zero0,hwrite,Or.inr rfl,zero0.footprint.at_mem i⟩
  have hy : (g).accessesAddress 11 address ⟨1,i.val⟩ :=
    ⟨hlayout,_,readAccess value,hread,Or.inl rfl,zero0.footprint.at_mem i⟩
  have hb : (g).bulkCompletionCause matching ((g).wgmmaAwareBaseCausality barriers matching) ⟨1,i.val⟩ 7 11 :=
    ⟨10,address,address,actual_zero0_acquired profile value values rf co sc,hx,hy,
      ⟨_,hwrite,rfl⟩,⟨_,hread,rfl⟩,
      Or.inl ⟨rfl,(g).po_into_wgmma_base barriers matching
        (wait_before_load profile value values rf co sc)⟩⟩
  exact Or.inl (Or.inr (Or.inl hb))

#print axioms actual_zero0_to_load
end GraphFacts

end PTX.Tests.TmaConsumer

/- First-success memory-law consequences. Actual read/write provenance,
computed copy/API causality and independently proved no-mixed races force
scalar/output zero and descriptor preservation. Arbitrary-oracle polling
correctness and this consumer's joint consistency witness remain open. -/

namespace PTX.Tests.TmaConsumer
open PTX.Model PTX.Tests.TmaDataExecution

section ValueFacts
variable (profile : MachineProfile) (value : BitVec 64) (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => graph profile value values rf co sc

theorem actual_event_partition (id : Nat) (event : Event SymbolicByte)
    (he : (g).event? id = some event) :
    (id < 15 ∧ (prefixEvents value)[id]? = some event) ∨
    (15 ≤ id ∧ ∃ site ∈ observationSites,
      event = observerEvent geometry.launch site (values site.physical)) := by
  change (observedExecution profile value values).events[id]? = some event at he
  rw [actual_observed_events] at he
  by_cases hi : id < 15
  · exact Or.inl ⟨hi,by rwa [List.getElem?_append_left (by exact hi)] at he⟩
  · rw [List.getElem?_append_right (by change 15 ≤ id; omega)] at he
    obtain ⟨site,hs,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? he)
    exact Or.inr ⟨by omega,site,hs,rfl⟩

theorem actual_write_cases (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes id byte written) :
    (id = 7 ∧ zero0.atPhysical memory.layout byte written) ∨
    (id = 8 ∧ zero8.atPhysical memory.layout byte written) ∨
    (id = 12 ∧ (outputAccess value).atPhysical memory.layout byte written) := by
  obtain ⟨operation,hm,access,hw,hphysical⟩ := hw
  change (g).memory? id = some operation at hm
  change access.atPhysical memory.layout byte written at hphysical
  obtain ⟨event,he,hop⟩ : ∃ event, (g).event? id = some event ∧ event.memory? = some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases actual_event_partition profile value values rf co sc id event he with ⟨hi,hraw⟩ | ⟨_,site,_,rfl⟩
  · rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (id)))))))))))))))
    all_goals try omega
    all_goals
      simp only [prefixEvents,rawEvents,afterStore,afterLoad,afterBranch,
        afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
        MachineState.write,tma2DEvents,zeroData,loadEvent,storeEvent,descriptorEvent,controlEvent,
        List.getElem?_append,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals simp only [Event.memory?] at hop
    all_goals cases hop
    all_goals cases hw
    all_goals first
      | exact Or.inl ⟨rfl,hphysical⟩
      | exact Or.inr (Or.inl ⟨rfl,hphysical⟩)
      | exact Or.inr (Or.inr ⟨rfl,hphysical⟩)
  · cases hop
    cases hw

theorem zero_physical_bounds (access : MemoryAccess SymbolicByte)
    (ha : access = zero0 ∨ access = zero8) (byte : PhysicalByte) (written : SymbolicByte)
    (h : access.atPhysical memory.layout byte written) :
    byte.allocation = 1 ∧ access.footprint.base.toNat ≤ byte.offset ∧
      byte.offset < access.footprint.base.toNat + access.footprint.size := by
  obtain ⟨⟨space,offset⟩,hv,hl⟩ := h
  have hc : access.footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hs : space = .shared thread.cta := by
    rcases ha with rfl | rfl <;> exact hc.1
  subst space
  simp only [memory,PTX.Tests.TmaDataExecution.memory] at hl
  split at hl
  · cases hl
    exact ⟨rfl,hc.2⟩
  · cases hl

theorem output_physical_bounds (byte : PhysicalByte) (written : SymbolicByte)
    (h : (outputAccess value).atPhysical memory.layout byte written) :
    byte.allocation = 2 ∧ byte.offset < 8 := by
  obtain ⟨⟨space,offset⟩,hv,hl⟩ := h
  have hc : (outputAccess value).footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hs : space = .global 0 := hc.1
  have hb : offset.toNat < 8 := hc.2.2
  subst space
  simp [memory,hb] at hl
  cases hl
  exact ⟨rfl,hb⟩

theorem zero_write_payload (access : MemoryAccess SymbolicByte)
    (ha : access = zero0 ∨ access = zero8) (byte : PhysicalByte) (written : SymbolicByte)
    (h : access.atPhysical memory.layout byte written) : written = .bits 0 := by
  obtain ⟨address,hv,_⟩ := h
  unfold MemoryAccess.atAddress at hv
  split at hv
  · rcases ha with rfl | rfl <;> exact (Option.some.inj hv).symm
  · cases hv


theorem shared0_writer_unique (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation = 1 ∧ byte.offset < 8)
    (hw : (g).toByteGraph.writes id byte written) : id = 7 ∧ written = .bits 0 := by
  rcases actual_write_cases profile value values rf co sc id byte written hw with
    ⟨hid,hzero⟩ | ⟨hid,hzero⟩ | ⟨hid,hout⟩
  · exact ⟨hid,zero_write_payload zero0 (Or.inl rfl) byte written hzero⟩
  · have hbounds := zero_physical_bounds zero8 (Or.inr rfl) byte written hzero
    norm_num [zero8] at hbounds
    omega
  · have hbounds := output_physical_bounds value byte written hout
    omega

theorem actual_no_load_write (byte : PhysicalByte) (written : SymbolicByte) :
    ¬ (g).toByteGraph.writes 11 byte written := by
  intro hw
  rcases actual_write_cases profile value values rf co sc 11 byte written hw with
    ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega

theorem actual_load_zero_write_no_race (barriers : BarrierMatching) :
    ¬ (g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) 11 7 := by
  rintro ⟨byte,hconflict,hforward,hbackward,hstrong⟩
  rcases hconflict with ⟨_,_,(⟨⟨written,hw⟩,_⟩ | ⟨_,⟨written,hw⟩⟩)⟩
  · exact actual_no_load_write profile value values rf co sc byte written hw
  · have hz : zero0.atPhysical memory.layout byte written := by
      rcases actual_write_cases profile value values rf co sc 7 byte written hw with
        ⟨_,hz⟩ | ⟨h,_⟩ | ⟨h,_⟩
      · exact hz
      · omega
      · omega
    have hb := zero_physical_bounds zero0 (Or.inl rfl) byte written hz
    rcases byte with ⟨allocation,offset⟩
    have ha : allocation = 1 := hb.1
    have hi : offset < 8 := hb.2.2
    subst allocation
    exact hbackward (actual_zero0_to_load profile value values rf co sc barriers ⟨offset,hi⟩)

theorem actual_load_untainted (barriers : BarrierMatching) (i : Fin 8) :
    ¬ (g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers matching) 11 ⟨1,i.val⟩ := by
  rintro (⟨write,written,hw,hrace,_⟩ | ⟨first,last,a,b,ha,hb,hrace,_⟩)
  · obtain ⟨hwrite,_⟩ := shared0_writer_unique profile value values rf co sc write ⟨1,i.val⟩ written
      ⟨rfl,i.isLt⟩ hw
    subst write
    exact actual_load_zero_write_no_race profile value values rf co sc barriers hrace
  · obtain ⟨hfirst,_⟩ := shared0_writer_unique profile value values rf co sc first ⟨1,i.val⟩ a
      ⟨rfl,i.isLt⟩ ha
    obtain ⟨hlast,_⟩ := shared0_writer_unique profile value values rf co sc last ⟨1,i.val⟩ b
      ⟨rfl,i.isLt⟩ hb
    subst first; subst last
    obtain ⟨byte,hconflict,_⟩ := hrace
    exact hconflict.1 rfl

theorem actual_zero_write_byte (i : Fin 8) :
    (g).toByteGraph.writes 7 ⟨1,i.val⟩ (.bits 0) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero0⟩,?_,
    zero0,rfl,zero0.footprint.byteAt i,MemoryAccess.atAddress_byteAt zero0 i,shared_zero_byte_resolves i⟩
  change ((g).event? 7).bind Event.memory? = _
  rw [actual_prefix_event profile value values rf co sc 7 (by decide)]
  rfl

theorem actual_load_read_byte (i : Fin 8) :
    (g).toByteGraph.reads 11 ⟨1,i.val⟩ (integerBytes 8 value i) := by
  refine ⟨⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (readAccess value),none⟩,?_,
    readAccess value,rfl,(readAccess value).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (readAccess value) i,shared_zero_byte_resolves i⟩
  change ((g).event? 11).bind Event.memory? = _
  rw [actual_prefix_event profile value values rf co sc 11 (by decide)]
  rfl

theorem first_success_load_value_from_enabled_laws (barriers : BarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers matching)) :
    value = 0 := by
  apply integerBytes_injective 8 value 0
  intro i
  have hread := actual_load_read_byte profile value values rf co sc i
  have hwrite := actual_zero_write_byte profile value values rf co sc i
  have hz : integerBytes 8 value i = .bits 0 :=
    ByteGraph.observer_value_of_latest _ (g).po ((g).wgmmaAwareCause barriers matching)
      laws.sources laws.values laws.writeBeforeRead 11 7 ⟨1,i.val⟩
      (integerBytes 8 value i) (.bits 0) hread
      (actual_load_untainted profile value values rf co sc barriers i) hwrite
      (fun written hw => (shared0_writer_unique profile value values rf co sc 7 ⟨1,i.val⟩ written
        ⟨rfl,i.isLt⟩ hw).2)
      (actual_zero0_to_load profile value values rf co sc barriers i)
      (by
        intro source hs
        cases source with
        | initial => exact Or.inr (laws.coherenceStructure.2.2.2 ⟨1,i.val⟩ 7 (.bits 0) hwrite)
        | event write =>
          obtain ⟨written,hw⟩ := hs
          have heq := (shared0_writer_unique profile value values rf co sc write ⟨1,i.val⟩ written
            ⟨rfl,i.isLt⟩ hw).1
          subst write
          exact Or.inl rfl)
  rw [hz]
  simp [integerBytes,bitBytes]

#print axioms first_success_load_value_from_enabled_laws


theorem actual_read_cases (id : Nat) (byte : PhysicalByte) (readValue : SymbolicByte)
    (hr : (g).toByteGraph.reads id byte readValue) :
    (id = 6 ∧ descriptorAccess.atPhysical memory.layout byte readValue) ∨
    (id = 11 ∧ (readAccess value).atPhysical memory.layout byte readValue) ∨
    (∃ site ∈ observationSites,
      (g).event? id = some (observerEvent geometry.launch site (values site.physical)) ∧
      (MemoryAccess.mk (singletonFootprint site.address) (fun _ => values site.physical)).atPhysical
        memory.layout byte readValue) := by
  obtain ⟨operation,hm,access,hr,hphysical⟩ := hr
  change (g).memory? id = some operation at hm
  change access.atPhysical memory.layout byte readValue at hphysical
  obtain ⟨event,he,hop⟩ : ∃ event, (g).event? id = some event ∧ event.memory? = some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases actual_event_partition profile value values rf co sc id event he with ⟨hi,hraw⟩ | ⟨_,site,hs,rfl⟩
  · rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (id)))))))))))))))
    all_goals try omega
    all_goals
      simp only [prefixEvents,rawEvents,afterStore,afterLoad,afterBranch,
        afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
        MachineState.write,tma2DEvents,zeroData,loadEvent,storeEvent,descriptorEvent,controlEvent,
        List.getElem?_append,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals simp only [Event.memory?] at hop
    all_goals cases hop
    all_goals cases hr
    all_goals first
      | exact Or.inl ⟨rfl,hphysical⟩
      | exact Or.inr (Or.inl ⟨rfl,hphysical⟩)
  · cases hop
    cases hr
    exact Or.inr (Or.inr ⟨site,hs,he,hphysical⟩)

theorem descriptor_physical_allocation (byte : PhysicalByte) (readValue : SymbolicByte)
    (h : descriptorAccess.atPhysical memory.layout byte readValue) : byte.allocation = 0 := by
  obtain ⟨⟨space,offset⟩,hv,hl⟩ := h
  have hc : descriptorAccess.footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hs : space = .global 0 := hc.1
  have hb : 256 ≤ offset.toNat ∧ offset.toNat < 384 := hc.2
  have hsmall : ¬ offset.toNat < 8 := by omega
  subst space
  have heq : byte = ⟨0,offset.toNat-256⟩ := by
    simpa [memory,PTX.Tests.TmaDataExecution.memory,hsmall,hb] using hl.symm
  subst byte
  rfl

theorem shared_load_physical_bounds (byte : PhysicalByte) (readValue : SymbolicByte)
    (h : (readAccess value).atPhysical memory.layout byte readValue) :
    byte.allocation = 1 ∧ byte.offset < 8 := by
  obtain ⟨address,hv,hl⟩ := h
  have hc : (readAccess value).footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hcz : zero0.footprint.contains address := hc
  have hz : zero0.atPhysical memory.layout byte (.bits 0) :=
    ⟨address,by unfold MemoryAccess.atAddress; rw [dite_eq_left hcz]; rfl,hl⟩
  have hb := zero_physical_bounds zero0 (Or.inl rfl) byte (.bits 0) hz
  exact ⟨hb.1,hb.2.2⟩

theorem observer_physical_shape (site : GlobalObservationSite) (hs : site ∈ observationSites)
    (byte : PhysicalByte) (readValue : SymbolicByte)
    (h : (MemoryAccess.mk (singletonFootprint site.address) (fun _ => values site.physical)).atPhysical
      memory.layout byte readValue) :
    byte = site.physical ∧ readValue = values site.physical := by
  obtain ⟨address,hv,hl⟩ := h
  have hc : (singletonFootprint site.address).contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have ho : address.offset = site.address.offset := by
    apply BitVec.eq_of_toNat_eq
    have hn := hc.2
    dsimp [singletonFootprint] at hn
    omega
  have heq : address = site.address := by
    have hspace := hc.1
    cases address
    cases ha : site.address
    simp_all [singletonFootprint]
  subst address
  have hsite := observationDomain.resolved site hs
  have hbyte := Option.some.inj (hl.symm.trans hsite)
  unfold MemoryAccess.atAddress at hv
  rw [dite_eq_left hc] at hv
  exact ⟨hbyte,(Option.some.inj hv).symm⟩

theorem observer_allocation (site : GlobalObservationSite) (hs : site ∈ observationSites) :
    site.physical.allocation = 2 ∨ site.physical.allocation = 0 := by
  rcases List.mem_append.mp hs with hout | hdesc
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hout
    exact Or.inl rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hdesc
    exact Or.inr rfl


theorem output_store_to_observer (barriers : BarrierMatching) (id : Nat)
    (site : GlobalObservationSite) (hs : site ∈ observationSites)
    (he : (g).event? id = some (observerEvent geometry.launch site (values site.physical)))
    (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (outputAccess value).atPhysical memory.layout byte written)
    (hsite : byte = site.physical) :
    (g).wgmmaAwareCause barriers matching byte 12 id := by
  obtain ⟨address,hv,hl⟩ := hw
  have hc : (outputAccess value).footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hstore : (g).memory? 12 =
      some ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (outputAccess value)⟩ := by
    unfold ExecutionGraph.memory?
    rw [actual_prefix_event profile value values rf co sc 12 (by decide)]
    rfl
  have hread : (g).memory? id =
      some ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => values site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  have hsiteLayout : memory.layout site.address = some byte := by
    simpa [hsite] using observationDomain.resolved site hs
  have hreadContains : (singletonFootprint site.address).contains site.address := by
    simp [Footprint.contains,singletonFootprint]
  have hstoreAddress : (g).accessesAddress 12 address byte :=
    ⟨hl,_,outputAccess value,hstore,Or.inr rfl,hc⟩
  have hreadAddress : (g).accessesAddress id site.address byte :=
    ⟨hsiteLayout,_,⟨singletonFootprint site.address,fun _ => values site.physical⟩,
      hread,Or.inl rfl,hreadContains⟩
  let exitEvent : Event SymbolicByte := ⟨.program ⟨thread,8,0,0⟩,.threadExit⟩
  let endEvent : Event SymbolicByte := ⟨.boundary geometry.launch,.boundary .kernelEnd⟩
  have hx : (g).event? 13 = some exitEvent := by
    rw [actual_prefix_event profile value values rf co sc 13 (by decide)]
    rfl
  have hf : (g).event? 14 = some endEvent := by
    rw [actual_prefix_event profile value values rf co sc 14 (by decide)]
    rfl
  have hp : (g).po 12 13 := by
    refine ⟨⟨thread,7,0,0⟩,⟨thread,8,0,0⟩,?_,?_,rfl,Or.inl (by decide)⟩
    · unfold ExecutionGraph.programPoint
      rw [actual_prefix_event profile value values rf co sc 12 (by decide)]
      rfl
    · simp [ExecutionGraph.programPoint,hx,exitEvent,Event.programPoint,EventOrigin.programPoint]
  have hfinish : (g).completionSW 13 14 :=
    Or.inl ⟨exitEvent,endEvent,⟨thread,8,0,0⟩,geometry.launch,hx,hf,rfl,rfl,rfl,rfl,rfl⟩
  have hobserve : (g).completionSW 14 id :=
    (g).boundary_observer_completion_sw 14 id endEvent _ geometry.launch site.address
      hf rfl rfl he rfl ⟨_,rfl⟩
  have hord := (g).completion_cause_from_exit barriers byte 12 13 14 id address site.address
    .generic .generic hstoreAddress hreadAddress ⟨_,hstore,rfl⟩ ⟨_,hread,rfl⟩ (by decide)
    hp hfinish hobserve
  exact (g).copy_aware_cause_subset_wgmma_cause barriers matching byte
    ((g).ordinary_cause_subset_copy_aware_cause barriers matching byte hord)

#print axioms output_store_to_observer


theorem actual_write_location (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes id byte written) :
    (id = 7 ∧ byte.allocation = 1 ∧ byte.offset < 8) ∨
    (id = 8 ∧ byte.allocation = 1 ∧ 8 ≤ byte.offset ∧ byte.offset < 16) ∨
    (id = 12 ∧ byte.allocation = 2 ∧ byte.offset < 8) := by
  rcases actual_write_cases profile value values rf co sc id byte written hw with
    ⟨hid,hz⟩ | ⟨hid,hz⟩ | ⟨hid,ho⟩
  · have hb := zero_physical_bounds zero0 (Or.inl rfl) byte written hz
    exact Or.inl ⟨hid,hb.1,hb.2.2⟩
  · have hb := zero_physical_bounds zero8 (Or.inr rfl) byte written hz
    exact Or.inr (Or.inl ⟨hid,hb.1,hb.2.1,hb.2.2⟩)
  · exact Or.inr (Or.inr ⟨hid,output_physical_bounds value byte written ho⟩)

theorem actual_writes_unique_per_byte (x y : Nat) (byte : PhysicalByte) (a b : SymbolicByte)
    (hx : (g).toByteGraph.writes x byte a) (hy : (g).toByteGraph.writes y byte b) : x = y := by
  have hx := actual_write_location profile value values rf co sc x byte a hx
  have hy := actual_write_location profile value values rf co sc y byte b hy
  rcases hx with ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩ <;>
    rcases hy with ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩ <;> omega

theorem actual_write_read_ordered (barriers : BarrierMatching) (write read : Nat)
    (byte : PhysicalByte) (a b : SymbolicByte)
    (hw : (g).toByteGraph.writes write byte a) (hr : (g).toByteGraph.reads read byte b) :
    (g).wgmmaAwareCause barriers matching byte write read := by
  have hwrite := actual_write_location profile value values rf co sc write byte a hw
  rcases actual_read_cases profile value values rf co sc read byte b hr with
    ⟨rfl,hd⟩ | ⟨rfl,hl⟩ | ⟨site,hs,he,hobs⟩
  · have hd := descriptor_physical_allocation byte b hd
    rcases hwrite with ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  · have hload := shared_load_physical_bounds value byte b hl
    have hid : write = 7 := by
      rcases hwrite with ⟨hid,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩
      · exact hid
      · omega
      · omega
    subst write
    rcases byte with ⟨allocation,offset⟩
    have ha : allocation = 1 := hload.1
    have hi : offset < 8 := hload.2
    subst allocation
    exact actual_zero0_to_load profile value values rf co sc barriers ⟨offset,hi⟩
  · have hbyte := (observer_physical_shape values site hs byte b hobs).1
    have halloc := observer_allocation site hs
    have hid : write = 12 := by
      rcases hwrite with ⟨_,ha,_⟩ | ⟨_,ha,_,_⟩ | ⟨hid,_,_⟩
      · have hb := congrArg PhysicalByte.allocation hbyte
        omega
      · have hb := congrArg PhysicalByte.allocation hbyte
        omega
      · exact hid
    subst write
    have hout : (outputAccess value).atPhysical memory.layout byte a := by
      rcases actual_write_cases profile value values rf co sc 12 byte a hw with
        ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,hout⟩
      · omega
      · omega
      · exact hout
    exact output_store_to_observer profile value values rf co sc barriers read site hs he byte a hout hbyte

theorem actual_no_data_races (barriers : BarrierMatching) (x y : Nat) :
    ¬ (g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) x y := by
  rintro ⟨byte,⟨hne,_,(⟨⟨a,hx⟩,(⟨b,hy⟩ | ⟨b,hy⟩)⟩ | ⟨⟨a,hx⟩,⟨b,hy⟩⟩)⟩,hxy,hyx,_⟩
  · exact hxy (actual_write_read_ordered profile value values rf co sc barriers x y byte a b hx hy)
  · exact hne (actual_writes_unique_per_byte profile value values rf co sc x y byte a b hx hy)
  · exact hyx (actual_write_read_ordered profile value values rf co sc barriers y x byte b a hy hx)

theorem actual_no_mixed_size_race (barriers : BarrierMatching) :
    (g).toByteGraph.noMixedSizeRace (g).po ((g).wgmmaAwareCause barriers matching) := by
  intro x y hr
  exact False.elim (actual_no_data_races profile value values rf co sc barriers x y hr)

theorem first_success_load_value_from_memory_axioms (barriers : BarrierMatching)
    (laws : (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers matching)) :
    value = 0 :=
  first_success_load_value_from_enabled_laws profile value values rf co sc barriers
    (laws (actual_no_mixed_size_race profile value values rf co sc barriers))

#print axioms actual_no_mixed_size_race
#print axioms first_success_load_value_from_memory_axioms


theorem output_access_byte_resolves (i : Fin 8) :
    memory.layout ((outputAccess value).footprint.byteAt i) = some ⟨2,i.val⟩ := by
  have heq : (outputAccess value).footprint.byteAt i = (outputSite i).address := by
    simp [outputAccess,outputFootprint,outputSite,Footprint.byteAt]
  rw [heq]
  exact output_site_resolves i

theorem actual_output_write_byte (i : Fin 8) :
    (g).toByteGraph.writes 12 ⟨2,i.val⟩ (integerBytes 8 value i) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (outputAccess value)⟩,?_,
    outputAccess value,rfl,(outputAccess value).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (outputAccess value) i,output_access_byte_resolves value i⟩
  change ((g).event? 12).bind Event.memory? = _
  rw [actual_prefix_event profile value values rf co sc 12 (by decide)]
  rfl

theorem actual_observer_read (site : GlobalObservationSite) (hs : site ∈ observationSites) :
    ∃ id, (g).event? id = some (observerEvent geometry.launch site (values site.physical)) ∧
      (g).toByteGraph.reads id site.physical (values site.physical) := by
  have hm : observerEvent geometry.launch site (values site.physical) ∈
      (observedExecution profile value values).events := by
    rw [actual_observed_events]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨site,hs,rfl⟩)
  obtain ⟨id,hid⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨operation,access,hop,hr,hphysical⟩ :=
    (observedExecution profile value values).observer_reads_site site hs
  refine ⟨id,hid,operation,?_,access,hr,hphysical⟩
  change ((observedExecution profile value values).events[id]?.bind Event.memory?) = some operation
  rw [hid]
  exact hop

theorem actual_untainted (barriers : BarrierMatching) (id : Nat) (byte : PhysicalByte) :
    ¬ (g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers matching) id byte := by
  rintro (⟨write,v,_,hrace,_⟩ | ⟨first,last,a,b,_,_,hrace,_⟩)
  · exact actual_no_data_races profile value values rf co sc barriers id write hrace
  · exact actual_no_data_races profile value values rf co sc barriers first last hrace

theorem output_writer_unique (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation = 2) (hw : (g).toByteGraph.writes id byte written) : id = 12 := by
  rcases actual_write_location profile value values rf co sc id byte written hw with
    ⟨_,ha,_⟩ | ⟨_,ha,_,_⟩ | ⟨hid,_,_⟩
  · omega
  · omega
  · exact hid

theorem output_payload_unique (i : Fin 8) (written : SymbolicByte)
    (h : (outputAccess value).atPhysical memory.layout ⟨2,i.val⟩ written) :
    written = integerBytes 8 value i := by
  obtain ⟨⟨space,offset⟩,hv,hl⟩ := h
  have hc : (outputAccess value).footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hs : space = .global 0 := hc.1
  have hb : offset.toNat < 8 := hc.2.2
  subst space
  have hp : (PhysicalByte.mk 2 offset.toNat) = ⟨2,i.val⟩ := by
    simpa [memory,hb] using hl
  have hoffset := congrArg PhysicalByte.offset hp
  have haddr : (ByteAddress.mk (.global 0) offset) = outputFootprint.byteAt i := by
    have ho : offset = BitVec.ofNat 64 i.val := by
      apply BitVec.eq_of_toNat_eq
      have hm : i.val % 18446744073709551616 = i.val := Nat.mod_eq_of_lt (by have hi := i.isLt; omega)
      simpa [BitVec.toNat_ofNat,hm] using hoffset
    simp [outputFootprint,Footprint.byteAt,ho]
  have hcanonical := MemoryAccess.atAddress_byteAt (outputAccess value) i
  change (outputAccess value).atAddress (outputFootprint.byteAt i) = _ at hcanonical
  rw [← haddr] at hcanonical
  exact Option.some.inj (hv.symm.trans hcanonical)

theorem output_matches_actual_store (barriers : BarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers matching))
    (i : Fin 8) : values ⟨2,i.val⟩ = integerBytes 8 value i := by
  have hs : outputSite i ∈ observationSites :=
    List.mem_append_left _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  obtain ⟨id,he,hr⟩ := actual_observer_read profile value values rf co sc (outputSite i) hs
  have hw := actual_output_write_byte profile value values rf co sc i
  have hphysical : (outputAccess value).atPhysical memory.layout ⟨2,i.val⟩ (integerBytes 8 value i) :=
    ⟨(outputAccess value).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (outputAccess value) i,output_access_byte_resolves value i⟩
  apply ByteGraph.observer_value_of_latest _ (g).po ((g).wgmmaAwareCause barriers matching)
    laws.sources laws.values laws.writeBeforeRead id 12 ⟨2,i.val⟩
    (values ⟨2,i.val⟩) (integerBytes 8 value i) hr
    (actual_untainted profile value values rf co sc barriers id _) hw
  · intro written hwrite
    have hp : (outputAccess value).atPhysical memory.layout ⟨2,i.val⟩ written := by
      rcases actual_write_cases profile value values rf co sc 12 ⟨2,i.val⟩ written hwrite with
        ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,hp⟩
      · omega
      · omega
      · exact hp
    exact output_payload_unique value i written hp
  · exact output_store_to_observer profile value values rf co sc barriers id (outputSite i) hs he
      ⟨2,i.val⟩ _ hphysical rfl
  · intro source hsource
    cases source with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 ⟨2,i.val⟩ 12 _ hw)
    | event write =>
      obtain ⟨written,hwrite⟩ := hsource
      have hid := output_writer_unique profile value values rf co sc write ⟨2,i.val⟩ written rfl hwrite
      subst write
      exact Or.inl rfl

theorem first_success_observed_output_zero (barriers : BarrierMatching)
    (laws : (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers matching))
    (i : Fin 8) :
    (observedExecution profile value values).observe ⟨2,i.val⟩ = .bits 0 := by
  have enabled := laws (actual_no_mixed_size_race profile value values rf co sc barriers)
  have hv := first_success_load_value_from_enabled_laws profile value values rf co sc barriers enabled
  have hout := output_matches_actual_store profile value values rf co sc barriers enabled i
  rw [(observedExecution profile value values).observe_allocated 0 (BitVec.ofNat 64 i.val)
    ⟨2,i.val⟩ (output_site_resolves i)]
  simpa [hv,integerBytes,bitBytes,observedExecution] using hout

#print axioms first_success_observed_output_zero


theorem first_success_descriptor_frame (barriers : BarrierMatching)
    (laws : (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers matching))
    (i : Fin 128) :
    (observedExecution profile value values).observe ⟨0,i.val⟩ = initialBytes ⟨0,i.val⟩ := by
  have enabled := laws (actual_no_mixed_size_race profile value values rf co sc barriers)
  have hs : observationSite i ∈ observationSites :=
    List.mem_append_right _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  obtain ⟨id,he,hr⟩ := actual_observer_read profile value values rf co sc (observationSite i) hs
  have hframe : values ⟨0,i.val⟩ = initialBytes ⟨0,i.val⟩ :=
    ByteGraph.observer_value_of_no_write _ (g).po ((g).wgmmaAwareCause barriers matching)
      enabled.sources enabled.values id ⟨0,i.val⟩ (values ⟨0,i.val⟩) hr
      (actual_untainted profile value values rf co sc barriers id _)
      (by
        intro write written hw
        rcases actual_write_location profile value values rf co sc write ⟨0,i.val⟩ written hw with
          ⟨_,h,_⟩ | ⟨_,h,_,_⟩ | ⟨_,h,_⟩ <;> cases h)
  rw [(observedExecution profile value values).observe_allocated 0
    (BitVec.ofNat 64 (256+i.val)) ⟨0,i.val⟩ (descriptor_site_resolves i)]
  exact hframe

theorem first_success_nonzero_load_is_excluded (barriers : BarrierMatching)
    (hne : value ≠ 0) :
    ¬ (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers matching) := by
  intro laws
  exact hne (first_success_load_value_from_memory_axioms profile value values rf co sc barriers laws)

#print axioms first_success_descriptor_frame
#print axioms first_success_nonzero_load_is_excluded


theorem first_eleven_events_unchanged (id : Nat) (hi : id < 11) :
    (g).event? id = PTX.Tests.TmaDataExecution.reducedGraph.event? id := by
  rw [actual_prefix_event profile value values rf co sc id (by omega)]
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (id)))))))))))
  all_goals first | rfl | omega

theorem mbarrier_getter_unchanged (id : Nat) :
    (g).mbarrier? id = PTX.Tests.TmaDataExecution.reducedGraph.mbarrier? id := by
  unfold ExecutionGraph.mbarrier?
  by_cases hi : id < 15
  · rw [actual_prefix_event profile value values rf co sc id hi]
    rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (id)))))))))))))))
    all_goals rfl
  · have hold : PTX.Tests.TmaDataExecution.reducedGraph.event? id = none := by
      simp only [ExecutionGraph.event?,List.getElem?_eq_none_iff]
      change 13 ≤ id
      omega
    rw [hold]
    cases he : (g).event? id with
    | none => rfl
    | some event =>
      rcases actual_event_partition profile value values rf co sc id event he with
        ⟨h,_⟩ | ⟨_,site,_,rfl⟩
      · omega
      · rfl

theorem mbarrier_layout_same (id : Nat) (record : MBarrierRecord)
    (hm : (g).mbarrier? id = some record) :
    (g).layout record.address = PTX.Tests.TmaDataExecution.reducedGraph.layout record.address := by
  rw [mbarrier_getter_unchanged] at hm
  rcases actual_control_records id record hm with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem consumer_mbarrier_protocol :
    (g).MBarrierProtocol matching := by
  have h := generated_control_protocol
  constructor
  · exact h.uniqueHistory
  · intro id record hr
    have hold := hr
    rw [mbarrier_getter_unchanged] at hold
    obtain ⟨object,index,hl,hp⟩ := h.covers id record hold
    exact ⟨object,index,by rwa [mbarrier_layout_same profile value values rf co sc id record hr],hp⟩
  · intro object index id hp
    obtain ⟨record,hr,hl,hq⟩ := h.entries object index id hp
    have hrnew : (g).mbarrier? id = some record := by rwa [mbarrier_getter_unchanged]
    exact ⟨record,hrnew,by rwa [mbarrier_layout_same profile value values rf co sc id record hrnew],hq⟩
  · exact h.initial
  · intro object index id record hp hr
    rw [mbarrier_getter_unchanged] at hr
    exact h.transition object index id record hp hr
  · intro object i j a b ha hb hpo
    have hca := (control_history_positions object i a ha).2
    have hcb := (control_history_positions object j b hb).2
    have hsmallA : a < 11 := by rcases hca with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
    have hsmallB : b < 11 := by rcases hcb with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
    have hpa : (g).programPoint a = PTX.Tests.TmaDataExecution.reducedGraph.programPoint a := by
      unfold ExecutionGraph.programPoint
      rw [first_eleven_events_unchanged profile value values rf co sc a hsmallA]
    have hpb : (g).programPoint b = PTX.Tests.TmaDataExecution.reducedGraph.programPoint b := by
      unfold ExecutionGraph.programPoint
      rw [first_eleven_events_unchanged profile value values rf co sc b hsmallB]
    exact h.programOrder object i j a b ha hb (by simpa only [ExecutionGraph.po,hpa,hpb] using hpo)
  · intro object index id record wait token hp hr hop ht
    rw [mbarrier_getter_unchanged] at hr
    obtain ⟨ai,arrival,ar,count,drop,tx,nc,state,hbefore,hpos,har,hao,hs,hepoch,hphase⟩ :=
      h.tokenOrigin object index id record wait token hp hr hop ht
    exact ⟨ai,arrival,ar,count,drop,tx,nc,state,hbefore,hpos,
      by rwa [mbarrier_getter_unchanged],hao,hs,hepoch,hphase⟩
  · intro object index id record count drop tx noComplete token state hp hr hop hs hpositive
    rw [mbarrier_getter_unchanged] at hr
    obtain ⟨wi,waitId,wr,wait,waitState,hbefore,hpos,hwr,hwo,htrue,hobserves,hws,hepoch⟩ :=
      h.primaryReuseWait object index id record count drop tx noComplete token state hp hr hop hs hpositive
    exact ⟨wi,waitId,wr,wait,waitState,hbefore,hpos,
      by rwa [mbarrier_getter_unchanged],hwo,htrue,hobserves,hws,hepoch⟩

#print axioms consumer_mbarrier_protocol


theorem async_issue_getter_unchanged (id : Nat) :
    (g).asyncIssue? id = PTX.Tests.TmaDataExecution.reducedGraph.asyncIssue? id := by
  unfold ExecutionGraph.asyncIssue?
  by_cases hi : id < 15
  · rw [actual_prefix_event profile value values rf co sc id hi]
    rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (id)))))))))))))))
    all_goals rfl
  · have hold : PTX.Tests.TmaDataExecution.reducedGraph.event? id = none := by
      simp only [ExecutionGraph.event?,List.getElem?_eq_none_iff]
      change 13 ≤ id
      omega
    rw [hold]
    cases he : (g).event? id with
    | none => rfl
    | some event =>
      rcases actual_event_partition profile value values rf co sc id event he with
        ⟨h,_⟩ | ⟨_,site,_,rfl⟩
      · omega
      · rfl

theorem async_identity_getter_unchanged (id : Nat) :
    ((g).event? id).bind (fun e => e.origin.asyncIdentity?) =
      (PTX.Tests.TmaDataExecution.reducedGraph.event? id).bind (fun e => e.origin.asyncIdentity?) := by
  by_cases hi : id < 15
  · rw [actual_prefix_event profile value values rf co sc id hi]
    rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (id)))))))))))))))
    all_goals rfl
  · have hold : PTX.Tests.TmaDataExecution.reducedGraph.event? id = none := by
      simp only [ExecutionGraph.event?,List.getElem?_eq_none_iff]
      change 13 ≤ id
      omega
    rw [hold]
    cases he : (g).event? id with
    | none => rfl
    | some event =>
      rcases actual_event_partition profile value values rf co sc id event he with
        ⟨h,_⟩ | ⟨_,site,_,rfl⟩
      · omega
      · rfl

theorem async_effects_unchanged (issue effect : Nat) :
    (g).asyncEffectOf issue effect ↔ PTX.Tests.TmaDataExecution.reducedGraph.asyncEffectOf issue effect := by
  constructor
  · rintro ⟨point,record,event,hi,he,hid⟩
    rw [async_issue_getter_unchanged] at hi
    have h : ((g).event? effect).bind (fun e => e.origin.asyncIdentity?) = some record.identity := by
      rw [he]; exact hid
    rw [async_identity_getter_unchanged] at h
    obtain ⟨event,he,hid⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨point,record,event,hi,he,hid⟩
  · rintro ⟨point,record,event,hi,he,hid⟩
    have hi' : (g).asyncIssue? issue = some (point,record) := by rwa [async_issue_getter_unchanged]
    have h : (PTX.Tests.TmaDataExecution.reducedGraph.event? effect).bind
        (fun e => e.origin.asyncIdentity?) = some record.identity := by rw [he]; exact hid
    rw [← async_identity_getter_unchanged profile value values rf co sc] at h
    obtain ⟨event,he,hid⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨point,record,event,hi',he,hid⟩

theorem bulk_complete_tx_unchanged (issue complete : Nat) :
    (g).bulkCompleteTxOf issue complete ↔
      PTX.Tests.TmaDataExecution.reducedGraph.bulkCompleteTxOf issue complete := by
  simp only [ExecutionGraph.bulkCompleteTxOf,async_issue_getter_unchanged,
    async_effects_unchanged,mbarrier_getter_unchanged]

theorem consumer_bulk_completion_protocol :
    (g).BulkCompletionProtocol := by
  constructor
  · intro issue point record address bytes hi hc
    rw [async_issue_getter_unchanged] at hi
    obtain ⟨complete,hc⟩ := generated_bulk_completion_protocol.present issue point record address bytes hi hc
    exact ⟨complete,(bulk_complete_tx_unchanged profile value values rf co sc issue complete).mpr hc⟩
  · intro issue a b ha hb
    exact generated_bulk_completion_protocol.unique issue a b
      ((bulk_complete_tx_unchanged profile value values rf co sc issue a).mp ha)
      ((bulk_complete_tx_unchanged profile value values rf co sc issue b).mp hb)
  · intro id event record count he ha hk hop
    have hm : (g).mbarrier? id = some record := by simp [ExecutionGraph.mbarrier?,he,hk]
    rw [mbarrier_getter_unchanged] at hm
    obtain ⟨rfl,rfl,rfl⟩ := only_actual_complete_tx id record count hm hop
    exact ⟨4,actual_own_complete_tx profile value values rf co sc⟩

#print axioms consumer_bulk_completion_protocol

end ValueFacts
end PTX.Tests.TmaConsumer

namespace PTX.Tests.TmaConsumer
open PTX.Model PTX.Tests.TmaDataExecution

def witnessValues (byte : PhysicalByte) : SymbolicByte :=
  if byte.allocation = 2 ∧ byte.offset < 8 then .bits 0 else initialBytes byte
def chosenSource (read : Nat) (byte : PhysicalByte) : WriteSource :=
  if read = 11 then .event 7 else if byte.allocation = 2 then .event 12 else .initial
noncomputable def witnessShape (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  graph profile 0 witnessValues (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)
noncomputable def consumerRF (profile : MachineProfile) (byte : PhysicalByte)
    (source : WriteSource) (read : Nat) : Prop :=
  source = chosenSource read byte ∧ (witnessShape profile).toByteGraph.readsByte read byte
noncomputable def consumerCO (profile : MachineProfile) (byte : PhysicalByte)
    (source target : WriteSource) : Prop :=
  source = .initial ∧ ∃ write written, target = .event write ∧
    (witnessShape profile).toByteGraph.writes write byte written
noncomputable def consumerMemoryGraph (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  graph profile 0 witnessValues (consumerRF profile) (consumerCO profile) (fun _ _ => False)

theorem actual_descriptor_initial_value (byte : PhysicalByte) (readValue : SymbolicByte)
    (h : descriptorAccess.atPhysical memory.layout byte readValue) :
    initialBytes byte = readValue := by
  have halloc := descriptor_physical_allocation byte readValue h
  obtain ⟨⟨space,offset⟩,hv,hl⟩ := h
  have hc : descriptorAccess.footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hs : space = .global 0 := hc.1
  have hb : 256 ≤ offset.toNat ∧ offset.toNat < 384 := hc.2
  have hsmall : ¬ offset.toNat < 8 := by omega
  subst space
  have hOld : descriptorAccess.atPhysical PTX.Tests.TmaDataExecution.memory.layout byte readValue :=
    ⟨⟨.global 0,offset⟩,hv,by simpa [memory,hsmall] using hl⟩
  have hvOld := PTX.Tests.TmaDataExecution.descriptor_reads_initial byte readValue hOld
  simpa [initialBytes,halloc] using hvOld

theorem read_access_zero : readAccess (0 : BitVec 64) = zero0 := by
  have hb : integerBytes 8 (0 : BitVec 64) = fun _ => SymbolicByte.bits 0 := by
    funext i
    simp [integerBytes,bitBytes]
  change MemoryAccess.mk zero0.footprint (integerBytes 8 (0 : BitVec 64)) = zero0
  rw [hb]
  rfl

theorem observer_not_load (profile : MachineProfile) (id : Nat) (site : GlobalObservationSite)
    (he : (witnessShape profile).event? id =
      some (observerEvent geometry.launch site (witnessValues site.physical))) : id ≠ 11 := by
  intro hid
  subst id
  have hl : (witnessShape profile).event? 11 = some (loadEvent 0) := by
    unfold witnessShape
    rw [actual_prefix_event profile 0 witnessValues (fun _ _ _ => False) (fun _ _ _ => False)
      (fun _ _ => False) 11 (by decide)]
    rfl
  have hkind := congrArg Event.origin (Option.some.inj (hl.symm.trans he))
  cases hkind

theorem chosen_source_value (profile : MachineProfile) (read : Nat) (byte : PhysicalByte)
    (readValue : SymbolicByte)
    (hr : (witnessShape profile).toByteGraph.reads read byte readValue) :
    (witnessShape profile).toByteGraph.sourceValue byte (chosenSource read byte) readValue := by
  rcases actual_read_cases profile 0 witnessValues (fun _ _ _ => False) (fun _ _ _ => False)
    (fun _ _ => False) read byte readValue hr with
    ⟨rfl,hd⟩ | ⟨rfl,hl⟩ | ⟨site,hs,he,hobs⟩
  · have ha := descriptor_physical_allocation byte readValue hd
    have hsource : chosenSource 6 byte = .initial := by simp [chosenSource,ha]
    rw [hsource]
    exact actual_descriptor_initial_value byte readValue hd
  · have hz := hl
    rw [read_access_zero] at hz
    have hv := zero_write_payload zero0 (Or.inl rfl) byte readValue hz
    have hb := shared_load_physical_bounds 0 byte readValue hl
    subst readValue
    rcases byte with ⟨allocation,offset⟩
    have ha : allocation = 1 := hb.1
    have hi : offset < 8 := hb.2
    subst allocation
    change (witnessShape profile).toByteGraph.writes 7 ⟨1,offset⟩ (.bits 0)
    exact actual_zero_write_byte profile 0 witnessValues (fun _ _ _ => False)
      (fun _ _ _ => False) (fun _ _ => False) ⟨offset,hi⟩
  · have hnot := observer_not_load profile read site he
    obtain ⟨hbyte,hv⟩ := observer_physical_shape witnessValues site hs byte readValue hobs
    subst byte
    subst readValue
    rcases List.mem_append.mp hs with hout | hdesc
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hout
      have hsource : chosenSource read (outputSite i).physical = .event 12 := by
        simp [chosenSource,hnot,outputSite]
      rw [hsource]
      change (witnessShape profile).toByteGraph.writes 12 ⟨2,i.val⟩ (witnessValues ⟨2,i.val⟩)
      have hw := actual_output_write_byte profile 0 witnessValues (fun _ _ _ => False)
        (fun _ _ _ => False) (fun _ _ => False) i
      simpa [witnessShape,witnessValues,i.isLt,integerBytes,bitBytes] using hw
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hdesc
      have hsource : chosenSource read (observationSite i).physical = .initial := by
        simp [chosenSource,hnot,observationSite]
      rw [hsource]
      rfl

#print axioms chosen_source_value


theorem consumer_rf_endpoints (profile : MachineProfile) :
    (consumerMemoryGraph profile).rfEndpoints := by
  rintro byte source read ⟨rfl,⟨readValue,hr⟩⟩
  exact ⟨⟨readValue,hr⟩,readValue,chosen_source_value profile read byte readValue hr⟩

theorem consumer_co_endpoints (profile : MachineProfile) :
    (consumerMemoryGraph profile).coEndpoints := by
  rintro byte source target ⟨rfl,write,written,rfl,hw⟩
  exact ⟨⟨initialBytes byte,rfl⟩,written,hw⟩

theorem consumer_read_source_law (profile : MachineProfile) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) :
    (consumerMemoryGraph profile).toByteGraph.ReadSourceLaw po cause := by
  intro read byte ⟨readValue,hr⟩ _
  refine ⟨chosenSource read byte,⟨readValue,chosen_source_value profile read byte readValue hr⟩,
    ⟨rfl,readValue,hr⟩,?_⟩
  intro source hs
  exact hs.1

theorem consumer_value_agreement (profile : MachineProfile) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) :
    (consumerMemoryGraph profile).toByteGraph.ValueAgreement po cause := by
  rintro read byte source readValue hr _ ⟨rfl,_⟩
  exact chosen_source_value profile read byte readValue hr

theorem consumer_coherence_structure (profile : MachineProfile) :
    (consumerMemoryGraph profile).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,consumer_co_endpoints profile,?_⟩
  · rintro byte source ⟨rfl,write,written,h,_⟩
    cases h
  · rintro byte x y z ⟨rfl,write,written,rfl,_⟩ ⟨h,_⟩
    cases h
  · intro byte write written hw
    exact ⟨rfl,write,written,rfl,hw⟩

#print axioms consumer_value_agreement
#print axioms consumer_coherence_structure


theorem witness_event_partition (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (consumerMemoryGraph profile).event? id = some event) :
    (id < 15 ∧ (prefixEvents 0)[id]? = some event) ∨
    (15 ≤ id ∧ ∃ site ∈ observationSites,
      event = observerEvent geometry.launch site (witnessValues site.physical)) :=
  actual_event_partition profile 0 witnessValues (consumerRF profile) (consumerCO profile)
    (fun _ _ => False) id event he

theorem witness_kind_inventory (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (consumerMemoryGraph profile).event? id = some event) : fixtureKind event.kind := by
  rcases witness_event_partition profile id event he with ⟨_,hraw⟩ | ⟨_,site,_,rfl⟩
  · have hmem := List.mem_of_getElem? hraw
    simp only [prefixEvents,rawEvents,afterStore,afterLoad,afterBranch,
      afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
      MachineState.write,tma2DEvents,zeroData,loadEvent,storeEvent,descriptorEvent,controlEvent,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals trivial
  · trivial

theorem witness_writes_unscoped (profile : MachineProfile) (id : Nat)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (hm : (consumerMemoryGraph profile).memory? id = some operation)
    (hw : operation.write = some access) : operation.attributes.effectiveScope = none := by
  obtain ⟨event,he,hop⟩ : ∃ event, (consumerMemoryGraph profile).event? id = some event ∧
      event.memory? = some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases witness_event_partition profile id event he with ⟨hi,hraw⟩ | ⟨_,site,_,rfl⟩
  · rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (id)))))))))))))))
    all_goals try omega
    all_goals
      simp only [prefixEvents,rawEvents,afterStore,afterLoad,afterBranch,
        afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
        MachineState.write,tma2DEvents,zeroData,loadEvent,storeEvent,descriptorEvent,controlEvent,
        List.getElem?_append,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals simp only [Event.memory?] at hop
    all_goals cases hop
    all_goals cases hw
    all_goals rfl
  · cases hop
    cases hw

theorem witness_no_strong_write (profile : MachineProfile) (id : Nat) :
    ¬ (consumerMemoryGraph profile).strongWrite id := by
  rintro ⟨event,he,operation,access,scope,hm,hw,hs⟩
  have hg : (consumerMemoryGraph profile).memory? id = some operation := by
    simp [ExecutionGraph.memory?,he,hm]
  rw [witness_writes_unscoped profile id operation access hg hw] at hs
  cases hs

theorem witness_no_async_wait (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).asyncWait? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.asyncWait?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.asyncWait?,fixtureKind]

theorem witness_no_proxy_event (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (fence : ProxyFence) (he : (consumerMemoryGraph profile).event? id = some event) :
    event.kind ≠ .proxyFence fence := by
  have hk := witness_kind_inventory profile id event he
  intro h
  simp [h,fixtureKind] at hk

def witnessOrdinalShape (id : Nat) (event : Event SymbolicByte) : Prop :=
  match event.origin with
  | .observer _ _ => 15 ≤ id
  | .asynchronous _ _ _ _ => 6 ≤ id ∧ id ≤ 9
  | .program _ => match event.kind with
    | .threadStart => id = 1
    | .threadExit => id = 13
    | _ => True
  | .boundary _ => match event.kind with
    | .boundary .kernelStart => id = 0
    | .boundary .kernelEnd => id = 14
    | _ => False

theorem witness_event_ordinals (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (consumerMemoryGraph profile).event? id = some event) : witnessOrdinalShape id event := by
  rcases witness_event_partition profile id event he with ⟨hi,hraw⟩ | ⟨hi,site,_,rfl⟩
  · rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (id)))))))))))))))
    all_goals try omega
    all_goals
      simp only [prefixEvents,rawEvents,afterStore,afterLoad,afterBranch,
        afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
        MachineState.write,tma2DEvents,zeroData,loadEvent,storeEvent,descriptorEvent,controlEvent,
        List.getElem?_append,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals norm_num [witnessOrdinalShape]
  · exact hi

theorem witness_program_ordinals (profile : MachineProfile) (id : Nat) (point : ProgramPoint)
    (hp : (consumerMemoryGraph profile).programPoint id = some point) :
    point.phase = 0 ∧
      ((point.instruction = 0 ∧ id = 1) ∨ (point.instruction = 1 ∧ id = 2) ∨
       (point.instruction = 2 ∧ id = 3) ∨ (point.instruction = 3 ∧ (id = 4 ∨ id = 5)) ∨
       (point.instruction = 4 ∧ id = 10) ∨ (point.instruction = 6 ∧ id = 11) ∨
       (point.instruction = 7 ∧ id = 12) ∨ (point.instruction = 8 ∧ id = 13)) := by
  obtain ⟨event,he,hp⟩ : ∃ event, (consumerMemoryGraph profile).event? id = some event ∧
      event.programPoint = some point := by
    simpa only [ExecutionGraph.programPoint,Option.bind_eq_some_iff] using hp
  rcases witness_event_partition profile id event he with ⟨hi,hraw⟩ | ⟨_,site,_,rfl⟩
  · rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (id)))))))))))))))
    all_goals try omega
    all_goals
      simp only [prefixEvents,rawEvents,afterStore,afterLoad,afterBranch,
        afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
        MachineState.write,tma2DEvents,zeroData,loadEvent,storeEvent,descriptorEvent,controlEvent,
        List.getElem?_append,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals simp only [Event.programPoint,EventOrigin.programPoint] at hp
    all_goals cases hp
    all_goals simp
  · cases hp

theorem witness_po_forward (profile : MachineProfile) (x y : Nat)
    (h : (consumerMemoryGraph profile).po x y) : x < y := by
  obtain ⟨p,q,hp,hq,hbefore⟩ := h
  obtain ⟨hpp,hp⟩ := witness_program_ordinals profile x p hp
  obtain ⟨hqp,hq⟩ := witness_program_ordinals profile y q hq
  have hi : p.instruction < q.instruction := by have hb := hbefore.2; omega
  rcases hp with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl | rfl⟩ |
    ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    rcases hq with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl | rfl⟩ |
      ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

#print axioms witness_po_forward


theorem read_initial_allocation (profile : MachineProfile) (read : Nat) (byte : PhysicalByte)
    (hr : (consumerMemoryGraph profile).toByteGraph.readsByte read byte)
    (hsource : chosenSource read byte = .initial) : byte.allocation = 0 := by
  have hnot : byte.allocation ≠ 2 := by
    intro htwo
    by_cases hread : read = 11 <;> simp [chosenSource,hread,htwo] at hsource
  obtain ⟨readValue,hr⟩ := hr
  rcases actual_read_cases profile 0 witnessValues (consumerRF profile) (consumerCO profile)
      (fun _ _ => False) read byte readValue hr with
    ⟨rfl,hd⟩ | ⟨rfl,hl⟩ | ⟨site,hs,he,hobs⟩
  · exact descriptor_physical_allocation byte readValue hd
  · simp [chosenSource] at hsource
  · have hb := (observer_physical_shape witnessValues site hs byte readValue hobs).1
    have ha := observer_allocation site hs
    have heq := congrArg PhysicalByte.allocation hb
    omega

theorem consumer_rf_initial_allocation (profile : MachineProfile) (byte : PhysicalByte) (read : Nat)
    (hrf : (consumerMemoryGraph profile).rf byte .initial read) : byte.allocation = 0 :=
  read_initial_allocation profile read byte hrf.2 hrf.1.symm

theorem consumer_rf_forward (profile : MachineProfile) (byte : PhysicalByte) (write read : Nat)
    (hrf : (consumerMemoryGraph profile).rf byte (.event write) read) : write < read := by
  obtain ⟨hsource,⟨readValue,hr⟩⟩ := hrf
  by_cases hread : read = 11
  · subst read
    have hw : write = 7 := by simpa [chosenSource] using hsource
    subst write
    decide
  · by_cases htwo : byte.allocation = 2
    · have hw : write = 12 := by simpa [chosenSource,hread,htwo] using hsource
      subst write
      rcases actual_read_cases profile 0 witnessValues (consumerRF profile) (consumerCO profile)
          (fun _ _ => False) read byte readValue hr with
        ⟨rfl,hd⟩ | ⟨rfl,hl⟩ | ⟨site,hs,he,hobs⟩
      · have ha := descriptor_physical_allocation byte readValue hd
        omega
      · exact False.elim (hread rfl)
      · have ho := witness_event_ordinals profile read _ he
        have hb : 15 ≤ read := by simpa [witnessOrdinalShape,observerEvent] using ho
        omega
    · simp [chosenSource,hread,htwo] at hsource

theorem consumer_no_from_read (profile : MachineProfile) (byte : PhysicalByte) (read write : Nat) :
    ¬ (consumerMemoryGraph profile).toByteGraph.fr byte read write := by
  rintro ⟨source,hrf,hco⟩
  obtain ⟨rfl,write',written,heq,hw⟩ := hco
  cases heq
  have ha := consumer_rf_initial_allocation profile byte read hrf
  rcases actual_write_location profile 0 witnessValues (consumerRF profile) (consumerCO profile)
      (fun _ _ => False) write byte written hw with
    ⟨_,hb,_⟩ | ⟨_,hb,_,_⟩ | ⟨_,hb,_⟩ <;> omega

theorem consumer_communication_forward (profile : MachineProfile) (x y : Nat)
    (h : (consumerMemoryGraph profile).toByteGraph.communication x y) : x < y := by
  rcases h with ⟨byte,hrf | hco | hfr⟩
  · exact consumer_rf_forward profile byte x y hrf
  · cases hco.1
  · exact False.elim (consumer_no_from_read profile byte x y hfr)

theorem consumer_observation_forward (profile : MachineProfile) (x y : Nat)
    (h : (consumerMemoryGraph profile).toByteGraph.Observation (consumerMemoryGraph profile).po x y) :
    x < y := by
  induction h with
  | direct _ hr =>
    obtain ⟨byte,hr⟩ := hr
    exact consumer_rf_forward profile byte _ _ hr
  | throughRMW _ _ _ ihFirst ihLast => exact Nat.lt_trans ihFirst ihLast

theorem consumer_sc_per_location (profile : MachineProfile) :
    (consumerMemoryGraph profile).toByteGraph.SCPerLocation (consumerMemoryGraph profile).po := by
  intro slice _ id hpath
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r := fun x y : Nat => x < y) (fun {_ _ _} a b => Nat.lt_trans a b)
  apply Rel.tc_mono (s := fun x y : Nat => x < y) _ hpath
  rintro x y ⟨_,hpo | ⟨_,hcomm⟩,_⟩
  · exact witness_po_forward profile x y hpo
  · exact consumer_communication_forward profile x y hcomm

theorem consumer_rf_same_write_source (profile : MachineProfile) (read write : Nat)
    (byte other : PhysicalByte) (written : SymbolicByte)
    (hrf : (consumerMemoryGraph profile).rf byte (.event write) read)
    (hw : (consumerMemoryGraph profile).toByteGraph.writes write other written) :
    chosenSource read other = .event write := by
  by_cases hr : read = 11
  · subst read
    have heq : write = 7 := by simpa [chosenSource] using hrf.1
    subst write
    rfl
  · by_cases hb : byte.allocation = 2
    · have heq : write = 12 := by simpa [chosenSource,hr,hb] using hrf.1
      subst write
      have ho : other.allocation = 2 := by
        rcases actual_write_location profile 0 witnessValues (consumerRF profile) (consumerCO profile)
            (fun _ _ => False) 12 other written hw with
          ⟨h,_,_⟩ | ⟨h,_,_,_⟩ | ⟨_,ho,_⟩
        · omega
        · omega
        · exact ho
      simp [chosenSource,hr,ho]
    · have h := hrf.1
      simp [chosenSource,hr,hb] at h

theorem consumer_single_copy (profile : MachineProfile) :
    (consumerMemoryGraph profile).toByteGraph.SingleCopyAtomicity (consumerMemoryGraph profile).po := by
  intro read write byte other source _ _ ⟨written,hw⟩ hrf hco hbad
  have hs : source = .initial := hco.1
  subst source
  have hsame := consumer_rf_same_write_source profile read write byte other written hrf hw
  have hinit : (.initial : WriteSource) = .event write := hbad.1.trans hsame
  cases hinit

#print axioms consumer_sc_per_location
#print axioms consumer_single_copy


theorem witness_async_issue_getter (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).asyncIssue? id = PTX.Tests.TmaDataExecution.reducedGraph.asyncIssue? id :=
  async_issue_getter_unchanged profile 0 witnessValues (consumerRF profile) (consumerCO profile)
    (fun _ _ => False) id

theorem witness_mbarrier_getter (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).mbarrier? id = PTX.Tests.TmaDataExecution.reducedGraph.mbarrier? id :=
  mbarrier_getter_unchanged profile 0 witnessValues (consumerRF profile) (consumerCO profile)
    (fun _ _ => False) id



theorem witness_completion_sw_forward (profile : MachineProfile) (x y : Nat)
    (h : (consumerMemoryGraph profile).completionSW x y) : x < y := by
  rcases h with ⟨a,b,p,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨a,b,launch,address,hx,hy,ho,hk,hbo,_⟩ |
    ⟨a,b,p,launch,hx,hy,ho,hk,hbo,hbk,_⟩ |
    ⟨a,b,thread,instruction,agent,slot,launch,hx,hy,ho,hbo,hbk,_⟩
  all_goals
    have hxs := witness_event_ordinals profile x a hx
    have hys := witness_event_ordinals profile y b hy
    simp_all [witnessOrdinalShape]
  all_goals omega

theorem witness_mbarrier_sw_forward (profile : MachineProfile) (x y : Nat)
    (h : (consumerMemoryGraph profile).mbarrierPhaseSW matching x y) : x < y := by
  obtain ⟨object,ai,wi,ar,wr,wait,state,hx,hy,hlt,_⟩ := h
  have hcx := control_history_positions object ai x hx
  have hcy := control_history_positions object wi y hy
  clear hx hy
  obtain ⟨rfl,hx⟩ := hcx
  have hy := hcy.2
  clear hcy
  rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem witness_async_issue_forward (profile : MachineProfile) (x y : Nat)
    (h : (consumerMemoryGraph profile).asyncIssueOrder x y) : x < y := by
  obtain ⟨⟨point,record,event,hi,he,hidentity⟩,_,_⟩ := h
  rw [witness_async_issue_getter] at hi
  have hkind := witness_event_ordinals profile y event he
  have hpoint := actual_async_issues x point record hi
  rcases hpoint with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    cases ho : event.origin <;>
      simp [ho,EventOrigin.asyncIdentity?,dataIssue,descriptorIssue] at hidentity
    simp [witnessOrdinalShape,ho] at hkind
    omega


theorem witness_no_release_pattern (profile : MachineProfile) (first write : Nat) :
    ¬ (consumerMemoryGraph profile).ordinaryReleasePattern first write := by
  rintro (⟨_,hw,_⟩ | ⟨_,hw,_⟩) <;> exact witness_no_strong_write profile write hw

theorem witness_no_async_release_pattern (profile : MachineProfile) (first write : Nat) :
    ¬ (consumerMemoryGraph profile).asyncReleasePattern first write := by
  rintro ⟨issue,event,_,hw,_⟩
  exact witness_no_strong_write profile write hw

theorem witness_group_family (profile : MachineProfile) (issue : Nat) (point : ProgramPoint)
    (record : AsyncIssueRecord) (family : AsyncFamily)
    (hi : (consumerMemoryGraph profile).asyncIssue? issue = some (point,record))
    (hg : record.completion = .group family) : family = .bulkCopy := by
  rw [witness_async_issue_getter] at hi
  rcases actual_async_issues issue point record hi with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · cases hg
  · cases hg
    rfl

theorem witness_no_copy_read_write (profile : MachineProfile) (x y : Nat) :
    ¬ (consumerMemoryGraph profile).copyReadWriteOrder x y := by
  rintro ⟨issue,point,record,readOperation,writeOperation,hi,hfamily,_⟩
  have h := witness_group_family profile issue point record .copy hi hfamily
  cases h

theorem witness_no_group_completion (profile : MachineProfile) (x y : Nat) :
    ¬ (consumerMemoryGraph profile).groupCompletionOrder x y := by
  rintro ⟨issue,point,waitRecord,operation,_,_,hw,_⟩
  rw [witness_no_async_wait] at hw
  cases hw

theorem witness_no_wgmma_read (profile : MachineProfile) (operation read : Nat) :
    ¬ (consumerMemoryGraph profile).wgmmaReadOf operation read := by
  rintro ⟨issue,memory,⟨point,n,record,ip,ir,_,hi,_,_,_,hg⟩,_⟩
  have h := witness_group_family profile issue ip ir .wgmma hi hg
  cases h


theorem witness_ordinary_sw_forward (profile : MachineProfile) (barriers : BarrierMatching) (x y : Nat)
    (h : (consumerMemoryGraph profile).ordinarySW barriers x y) : x < y := by
  rcases h with hsc | hbarrier | hrelease | hcompletion
  · cases hsc
  · obtain ⟨a,b,p,q,ua,ub,hx,hy,ho,hbo,hk,_⟩ := hbarrier
    have hc := witness_kind_inventory profile x a hx
    simp [hk,fixtureKind] at hc
  · obtain ⟨write,read,hrelease,_,_,_⟩ := hrelease
    exact False.elim (witness_no_release_pattern profile x write hrelease)
  · exact witness_completion_sw_forward profile x y hcompletion

theorem witness_copy_order_forward (profile : MachineProfile) (barriers : BarrierMatching) (x y : Nat)
    (h : (consumerMemoryGraph profile).copyAwareOrder barriers matching x y) : x < y := by
  rcases h with hordinary | hrelease | hmbarrier | hissue | hcopy | hgroup
  · exact witness_ordinary_sw_forward profile barriers x y hordinary
  · obtain ⟨write,read,hrelease,_,_,_⟩ := hrelease
    rcases hrelease with h | h
    · exact False.elim (witness_no_release_pattern profile x write h)
    · exact False.elim (witness_no_async_release_pattern profile x write h)
  · exact witness_mbarrier_sw_forward profile x y hmbarrier
  · exact witness_async_issue_forward profile x y hissue
  · exact False.elim (witness_no_copy_read_write profile x y hcopy)
  · exact False.elim (witness_no_group_completion profile x y hgroup)

theorem witness_copy_base_forward (profile : MachineProfile) (barriers : BarrierMatching) (x y : Nat)
    (h : (consumerMemoryGraph profile).copyAwareBaseCausality barriers matching x y) : x < y := by
  induction h with
  | edge h =>
    rcases h with hpo | hcopy
    · exact witness_po_forward profile _ _ hpo
    · exact witness_copy_order_forward profile barriers _ _ hcopy
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hpo | hcopy
    · exact witness_po_forward profile _ _ hpo
    · exact witness_copy_order_forward profile barriers _ _ hcopy

theorem witness_no_wgmma_proxy_order (profile : MachineProfile) (x y : Nat) :
    ¬ (consumerMemoryGraph profile).wgmmaProxyFenceOrder x y := by
  rintro ⟨operation,event,fence,memory,access,_,he,hkind,_⟩
  exact witness_no_proxy_event profile x event fence he hkind

theorem witness_base_forward (profile : MachineProfile) (barriers : BarrierMatching) (x y : Nat)
    (h : (consumerMemoryGraph profile).wgmmaAwareBaseCausality barriers matching x y) : x < y := by
  induction h with
  | edge h =>
    rcases h with hcopy | hfence
    · exact witness_copy_base_forward profile barriers _ _ hcopy
    · exact False.elim (witness_no_wgmma_proxy_order profile _ _ hfence)
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hcopy | hfence
    · exact witness_copy_base_forward profile barriers _ _ hcopy
    · exact False.elim (witness_no_wgmma_proxy_order profile _ _ hfence)

#print axioms witness_base_forward


theorem witness_no_proxy_getter (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).proxyFence? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.proxyFence?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.proxyFence?,fixtureKind]

theorem witness_no_directional_fences (profile : MachineProfile) (release acquire : Nat) (ax ay : ByteAddress) :
    ¬ (consumerMemoryGraph profile).directionalProxyFences release acquire ax ay := by
  rintro ⟨rp,ap,rf,af,hr,_⟩
  rw [witness_no_proxy_getter] at hr
  cases hr

theorem witness_no_source_bridge (profile : MachineProfile) (base : Rel Nat) (byte : PhysicalByte)
    (x fence : Nat) (proxy : Proxy) :
    ¬ (consumerMemoryGraph profile).sourceProxyBridge base byte x fence proxy := by
  rintro ⟨event,record,source,he,hkind,_⟩
  exact witness_no_proxy_event profile fence event record he hkind

theorem witness_no_destination_bridge (profile : MachineProfile) (base : Rel Nat) (byte : PhysicalByte)
    (fence y : Nat) (proxy : Proxy) :
    ¬ (consumerMemoryGraph profile).destinationProxyBridge base byte fence y proxy := by
  rintro ⟨event,record,destination,he,hkind,_⟩
  exact witness_no_proxy_event profile fence event record he hkind

theorem witness_generic_leg_forward (profile : MachineProfile) (barriers : BarrierMatching)
    (x y : Nat) (ax ay : ByteAddress)
    (h : (consumerMemoryGraph profile).genericProxyLeg
      ((consumerMemoryGraph profile).wgmmaAwareBaseCausality barriers matching) x y ax ay) : x < y := by
  rcases h with ⟨_,hb⟩ | ⟨fence,event,_,_,hfirst,hlast⟩
  · exact witness_base_forward profile barriers x y hb
  · exact Nat.lt_trans (witness_base_forward profile barriers x fence hfirst)
      (witness_base_forward profile barriers fence y hlast)

theorem witness_proxy_base_forward (profile : MachineProfile) (barriers : BarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (consumerMemoryGraph profile).proxyPreservedBaseFor
      ((consumerMemoryGraph profile).wgmmaAwareBaseCausality barriers matching) byte x y) : x < y := by
  rcases h with (hbidirectional | hdirectional) | hcompletion
  · obtain ⟨ax,ay,px,py,_,_,_,_,hpath⟩ := hbidirectional
    rcases hpath with ⟨_,_,_,hb⟩ | ⟨_,_,_,hb⟩ |
      ⟨_,fence,hbridge,_⟩ | ⟨_,fence,hbridge,_⟩ | ⟨fence,last,hbridge,_⟩
    · exact witness_base_forward profile barriers x y hb
    · exact witness_base_forward profile barriers x y hb
    · exact False.elim (witness_no_source_bridge profile _ byte x fence px hbridge)
    · exact False.elim (witness_no_destination_bridge profile _ byte fence y py hbridge)
    · exact False.elim (witness_no_source_bridge profile _ byte x fence px hbridge)
  · obtain ⟨ax,ay,release,acquire,_,_,_,_,hf,_⟩ := hdirectional
    exact False.elim (witness_no_directional_fences profile release acquire ax ay hf)
  · obtain ⟨ax,ay,px,py,first,finish,_,_,_,_,_,hbefore,hcomp,hafter⟩ := hcompletion
    have hleft : x ≤ first := by
      rcases hbefore with h | h
      · omega
      · exact Nat.le_of_lt (witness_base_forward profile barriers x first h)
    have hright : finish ≤ y := by
      rcases hafter with h | h
      · omega
      · exact Nat.le_of_lt (witness_base_forward profile barriers finish y h)
    have hmiddle := witness_completion_sw_forward profile first finish hcomp
    omega

theorem witness_async_effect_bounds (profile : MachineProfile) (issue effect : Nat)
    (h : (consumerMemoryGraph profile).asyncEffectOf issue effect) : 6 ≤ effect ∧ effect ≤ 9 := by
  obtain ⟨point,record,event,hi,he,hid⟩ := h
  have hs := witness_event_ordinals profile effect event he
  cases ho : event.origin <;> simp [ho,EventOrigin.asyncIdentity?] at hid
  simpa [witnessOrdinalShape,ho] using hs

theorem witness_acquiring_wait_id (profile : MachineProfile) (wait : Nat) (record : MBarrierRecord)
    (hr : (consumerMemoryGraph profile).mbarrier? wait = some record)
    (ha : record.hasAcquire = true) : wait = 10 := by
  rw [witness_mbarrier_getter] at hr
  rcases actual_control_records wait record hr with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | rfl | (simp [initRecord,arrival,completion,MBarrierRecord.hasAcquire] at ha)

theorem witness_bulk_cause_forward (profile : MachineProfile) (barriers : BarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (consumerMemoryGraph profile).bulkCompletionCause matching
      ((consumerMemoryGraph profile).wgmmaAwareBaseCausality barriers matching) byte x y) : x < y := by
  obtain ⟨wait,ax,ay,hacq,_,_,_,_,hleg⟩ := h
  obtain ⟨issue,record,heffect,_,_,_,hr,ha⟩ := hacq
  have hwait := witness_acquiring_wait_id profile wait record hr ha
  subst wait
  have hb := witness_async_effect_bounds profile issue x heffect
  have hs := witness_generic_leg_forward profile barriers 10 y ax ay hleg
  omega

theorem witness_no_copy_mbarrier_cause (profile : MachineProfile) (base : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) :
    ¬ (consumerMemoryGraph profile).copyMBarrierCause matching base byte x y := by
  rintro ⟨wait,ax,ay,⟨copyIssue,arrivalIssue,arrival,record,_,_,htracks,_⟩,_⟩
  obtain ⟨point,copyRecord,hi,hfamily,_⟩ := htracks
  have h := witness_group_family profile copyIssue point copyRecord .copy hi hfamily
  cases h

theorem witness_descriptor_cause_forward (profile : MachineProfile) (barriers : BarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (consumerMemoryGraph profile).tmaDescriptorCompletionCause matching
      ((consumerMemoryGraph profile).wgmmaAwareBaseCausality barriers matching) byte x y) : x < y := by
  obtain ⟨wait,ax,ay,hacq,_,_,_,hleg⟩ := h
  obtain ⟨dataIssue,record,hpair,_,_,hr,ha⟩ := hacq
  obtain ⟨issue,point,issueRecord,memory,_,_,_,heffect,_⟩ :=
    (consumerMemoryGraph profile).tma_descriptor_completion_has_actual_read dataIssue x hpair
  have hwait := witness_acquiring_wait_id profile wait record hr ha
  subst wait
  have hb := witness_async_effect_bounds profile issue x heffect
  have hs := witness_generic_leg_forward profile barriers 10 y ax ay hleg
  omega

theorem witness_proxy_cause_forward (profile : MachineProfile) (barriers : BarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (consumerMemoryGraph profile).wgmmaAwareProxyPreserved barriers matching byte x y) : x < y := by
  rcases h with hbase | hbulk | hgroup | hcopy | hbulkWg | hcopyWg | hwg | hdesc
  · exact witness_proxy_base_forward profile barriers byte x y hbase
  · exact witness_bulk_cause_forward profile barriers byte x y hbulk
  · obtain ⟨wait,point,waitRecord,ax,ay,hw,_⟩ := hgroup
    rw [witness_no_async_wait] at hw
    cases hw
  · exact False.elim (witness_no_copy_mbarrier_cause profile _ byte x y hcopy)
  · obtain ⟨wait,operation,ax,ay,_,hr,_⟩ := hbulkWg
    exact False.elim (witness_no_wgmma_read profile operation y hr)
  · obtain ⟨wait,operation,fence,ax,ay,_,hr,_⟩ := hcopyWg
    exact False.elim (witness_no_wgmma_read profile operation y hr)
  · obtain ⟨operation,wait,point,waitRecord,ax,ay,hr,_⟩ := hwg
    exact False.elim (witness_no_wgmma_read profile operation x hr)
  · exact witness_descriptor_cause_forward profile barriers byte x y hdesc

theorem witness_cause_forward (profile : MachineProfile) (barriers : BarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : (consumerMemoryGraph profile).wgmmaAwareCause barriers matching byte x y) : x < y := by
  rcases h with h | ⟨middle,hobs,hproxy⟩
  · exact witness_proxy_cause_forward profile barriers byte x y h
  · exact Nat.lt_trans (consumer_observation_forward profile x middle hobs)
      (witness_proxy_cause_forward profile barriers byte middle y hproxy)

#print axioms witness_cause_forward


theorem constructed_consumer_memory_axioms (profile : MachineProfile) (barriers : BarrierMatching) :
    (consumerMemoryGraph profile).toByteGraph.MemoryAxioms (consumerMemoryGraph profile).po
      ((consumerMemoryGraph profile).wgmmaAwareCause barriers matching) := by
  intro _
  refine ⟨consumer_read_source_law profile _ _,consumer_value_agreement profile _ _,
    consumer_coherence_structure profile,?_,?_,?_,consumer_single_copy profile,?_,
    consumer_sc_per_location profile,?_,?_⟩
  · intro byte x y a b hne hx hy _
    exact False.elim (hne (actual_writes_unique_per_byte profile 0 witnessValues
      (consumerRF profile) (consumerCO profile) (fun _ _ => False) x y byte a b hx hy))
  · intro byte x y hrace
    exact False.elim (actual_no_data_races profile 0 witnessValues
      (consumerRF profile) (consumerCO profile) (fun _ _ => False) barriers x y ⟨byte,hrace⟩)
  · intro x y byte a b hx hy hc
    have heq := actual_writes_unique_per_byte profile 0 witnessValues
      (consumerRF profile) (consumerCO profile) (fun _ _ => False) x y byte a b hx hy
    subst y
    exact False.elim (Nat.lt_irrefl x (witness_cause_forward profile barriers byte x x hc))
  · intro atom write byte other source _ _ _ _ hco
    cases hco.1
  · intro read write byte _ _ hc hrf
    have hforward := consumer_rf_forward profile byte write read hrf
    have hbackward := witness_cause_forward profile barriers byte read write hc
    omega
  · intro write read byte source written hw hr _ hco hrf
    have hs : source = .initial := hco.1
    subst source
    have ha := consumer_rf_initial_allocation profile byte read hrf
    rcases actual_write_location profile 0 witnessValues (consumerRF profile) (consumerCO profile)
        (fun _ _ => False) write byte written hw with
      ⟨_,hb,_⟩ | ⟨_,hb,_,_⟩ | ⟨_,hb,_⟩ <;> omega

theorem constructed_consumer_enabled_laws (profile : MachineProfile) (barriers : BarrierMatching) :
    (consumerMemoryGraph profile).toByteGraph.EnabledMemoryLaws (consumerMemoryGraph profile).po
      ((consumerMemoryGraph profile).wgmmaAwareCause barriers matching) :=
  constructed_consumer_memory_axioms profile barriers
    (actual_no_mixed_size_race profile 0 witnessValues (consumerRF profile) (consumerCO profile)
      (fun _ _ => False) barriers)

def consumerWitness (profile : MachineProfile) : ConsistencyWitness :=
  { rf := consumerRF profile
    co := consumerCO profile
    sc := fun _ _ => False
    barriers := ⟨fun _ => 0⟩
    mbarriers := matching
    shuffles := ⟨fun _ => 0⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

theorem constructed_consumer_output (profile : MachineProfile) (i : Fin 8) :
    (observedExecution profile 0 witnessValues).observe ⟨2,i.val⟩ = .bits 0 :=
  first_success_observed_output_zero profile 0 witnessValues (consumerRF profile) (consumerCO profile)
    (fun _ _ => False) (consumerWitness profile).barriers
    (constructed_consumer_memory_axioms profile (consumerWitness profile).barriers) i

#print axioms constructed_consumer_memory_axioms
#print axioms constructed_consumer_enabled_laws
#print axioms constructed_consumer_output


theorem witness_no_placement (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).placementRead? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.placementRead?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.placementRead?,fixtureKind]

theorem witness_no_barrier_arrival (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).barrierArrival? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.barrierArrival?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.barrierArrival?,Event.barrierArrival?,fixtureKind]

theorem witness_no_barrier_return (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).barrierReturn? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.barrierReturn?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.barrierReturn?,Event.barrierReturn?,fixtureKind]

theorem witness_no_shuffle (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).shuffle? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.shuffle?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.shuffle?,Event.shuffle?,fixtureKind]

theorem witness_no_mma (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).mma16816? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.mma16816?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.mma16816?,fixtureKind]

theorem witness_no_ldmatrix (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).ldMatrix? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.ldMatrix?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.ldMatrix?,fixtureKind]

theorem witness_no_wgmma_issue (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).wgmmaIssue? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.wgmmaIssue?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.wgmmaIssue?,fixtureKind]

theorem witness_no_wgmma_control (profile : MachineProfile) (id : Nat) :
    (consumerMemoryGraph profile).wgmmaControl? id = none := by
  cases he : (consumerMemoryGraph profile).event? id with
  | none => simp [ExecutionGraph.wgmmaControl?,he]
  | some event =>
    have hk := witness_kind_inventory profile id event he
    cases event with
    | mk origin kind => cases origin <;> cases kind <;> simp_all [ExecutionGraph.wgmmaControl?,fixtureKind]

theorem witness_ownership (profile : MachineProfile) : (consumerMemoryGraph profile).eventOwnership := by
  intro id event he operation hm
  rcases witness_event_partition profile id event he with ⟨_,hraw⟩ | ⟨_,site,_,rfl⟩
  · have hmem := List.mem_of_getElem? hraw
    simp only [prefixEvents,rawEvents,afterStore,afterLoad,afterBranch,
      afterWait,afterTma,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
      MachineState.write,tma2DEvents,zeroData,loadEvent,storeEvent,descriptorEvent,controlEvent,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Event.memory?] at hm
    all_goals cases hm
    all_goals rfl
  · cases hm
    rfl

theorem witness_program_identity (profile : MachineProfile) :
    (consumerMemoryGraph profile).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  change ((observedExecution profile 0 witnessValues).events.filterMap Event.programPoint).Nodup
  rw [actual_observed_events,List.filterMap_append]
  have ho : (observationSites.map (fun site =>
      observerEvent geometry.launch site (witnessValues site.physical))).filterMap Event.programPoint = [] := by
    simp [List.filterMap_map,Function.comp_def,observerEvent,Event.programPoint,EventOrigin.programPoint]
  rw [ho,List.append_nil]
  decide

theorem witness_async_event_in_old_graph (profile : MachineProfile) (id : Nat) (event : Event SymbolicByte)
    (he : (consumerMemoryGraph profile).event? id = some event)
    (ha : event.origin.asyncIdentity?.isSome) :
    (PTX.Tests.TmaDataExecution.memoryWitnessGraph profile).event? id = some event := by
  have ho := witness_event_ordinals profile id event he
  have hsmall : id < 11 := by
    cases heo : event.origin <;> simp [heo,EventOrigin.asyncIdentity?] at ha
    have hb : 6 ≤ id ∧ id ≤ 9 := by simpa [witnessOrdinalShape,heo] using ho
    omega
  rw [PTX.Tests.TmaDataExecution.actual_prefix_event profile id (by omega)]
  rw [← first_eleven_events_unchanged profile 0 witnessValues (consumerRF profile) (consumerCO profile)
    (fun _ _ => False) id hsmall]
  exact he

theorem witness_async_slots (profile : MachineProfile) :
    (consumerMemoryGraph profile).uniqueAsyncOrigins := by
  intro x y first last issuer instruction agent slot hx hy hfirst hlast
  have hfx : first.origin.asyncIdentity?.isSome := by simp [hfirst,EventOrigin.asyncIdentity?]
  have hfy : last.origin.asyncIdentity?.isSome := by simp [hlast,EventOrigin.asyncIdentity?]
  exact PTX.Tests.TmaDataExecution.actual_async_slots profile x y first last issuer instruction agent slot
    (witness_async_event_in_old_graph profile x first hx hfx)
    (witness_async_event_in_old_graph profile y last hy hfy) hfirst hlast

theorem witness_async_identities (profile : MachineProfile) :
    (consumerMemoryGraph profile).AsyncIdentityRules := by
  constructor
  · intro id point record hi
    rw [witness_async_issue_getter] at hi
    rcases actual_async_issues id point record hi with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      exact ⟨rfl,rfl⟩
  · intro a b p q ra rb ha hb hid
    rw [witness_async_issue_getter] at ha hb
    rcases actual_async_issues a p ra ha with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rcases actual_async_issues b q rb hb with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp_all [dataIssue,descriptorIssue]
  · intro id event identity he hid
    have hsome : event.origin.asyncIdentity?.isSome := by rw [hid]; rfl
    have hold := witness_async_event_in_old_graph profile id event he hsome
    obtain ⟨issue,h⟩ := (PTX.Tests.TmaDataExecution.actual_async_identity_rules profile).knownEffect id event identity hold hid
    have hred := (PTX.Tests.TmaDataExecution.async_effect_projection_unchanged profile issue id).mp h
    exact ⟨issue,(async_effects_unchanged profile 0 witnessValues (consumerRF profile) (consumerCO profile)
      (fun _ _ => False) issue id).mpr hred⟩

theorem witness_no_sc (profile : MachineProfile) (id : Nat) : ¬ (consumerMemoryGraph profile).isSC id := by
  rintro ⟨event,he,scope,hk⟩
  have h := witness_kind_inventory profile id event he
  simp [hk,fixtureKind] at h

theorem witness_sc_structure (profile : MachineProfile) : (consumerMemoryGraph profile).SCStructure := by
  refine ⟨?_,?_,?_⟩
  · intro id h
    exact Rel.tc_of_transitive (r := (consumerMemoryGraph profile).sc)
      (fun {_ _ _} h _ => False.elim h) h
  · intro x y h; cases h
  · intro x y _ hx _
    exact False.elim (witness_no_sc profile x hx)

#print axioms witness_async_identities


theorem witness_prefix_lookup (profile : MachineProfile) (id : Nat) (hi : id < 15) :
    (consumerMemoryGraph profile).event? id = (prefixEvents 0)[id]? :=
  actual_prefix_event profile 0 witnessValues (consumerRF profile) (consumerCO profile)
    (fun _ _ => False) id hi



theorem witness_no_copy_mbarrier_family (profile : MachineProfile) (issue : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) (address : ByteAddress) (increment : Bool)
    (hi : (consumerMemoryGraph profile).asyncIssue? issue = some (point,record)) :
    record.completion ≠ .copyMBarrier address increment := by
  rw [witness_async_issue_getter] at hi
  rcases actual_async_issues issue point record hi with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    intro h <;> cases h

theorem witness_no_copy_mbarrier_arrival (profile : MachineProfile) (issue arrival : Nat) :
    ¬ (consumerMemoryGraph profile).copyMBarrierArrivalOf issue arrival := by
  rintro ⟨point,record,address,increment,control,hi,hfamily,_⟩
  exact witness_no_copy_mbarrier_family profile issue point record address increment hi hfamily

theorem witness_no_copy_mbarrier_reserve (profile : MachineProfile) (issue reserve : Nat) :
    ¬ (consumerMemoryGraph profile).copyMBarrierReserveOf issue reserve := by
  rintro ⟨point,record,address,event,reservePoint,control,hi,hfamily,_⟩
  exact witness_no_copy_mbarrier_family profile issue point record address true hi hfamily

theorem witness_copy_mbarrier_protocol (profile : MachineProfile) :
    (consumerMemoryGraph profile).CopyMBarrierProtocol matching := by
  constructor
  · intro issue point record address increment hi hc
    exact False.elim (witness_no_copy_mbarrier_family profile issue point record address increment hi hc)
  · intro issue a b ha _
    exact False.elim (witness_no_copy_mbarrier_arrival profile issue a ha)
  · intro issue point record address hi hc
    exact False.elim (witness_no_copy_mbarrier_family profile issue point record address true hi hc)
  · intro issue a b ha _
    exact False.elim (witness_no_copy_mbarrier_reserve profile issue a ha)
  · intro issue reserve arrival hr _
    exact False.elim (witness_no_copy_mbarrier_reserve profile issue reserve hr)
  · intro id event control count drop tx noComplete token he ha hk hop
    have hm : (consumerMemoryGraph profile).mbarrier? id = some control := by
      simp [ExecutionGraph.mbarrier?,he,hk]
    rw [witness_mbarrier_getter] at hm
    rcases actual_control_records id control hm with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases hop
    · have heq : (consumerMemoryGraph profile).event? 3 =
          some (controlEvent 2 .release arrival.operation) := by
        rw [witness_prefix_lookup profile 3 (by decide)]
        rfl
      have heq := Option.some.inj (he.symm.trans heq)
      subst event
      cases ha
    · cases hop
    · cases hop
  · intro id control count hm hop
    rw [witness_mbarrier_getter] at hm
    rcases actual_control_records id control hm with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases hop

theorem witness_mbarrier_serialization (profile : MachineProfile) (barriers : BarrierMatching) :
    ExecutionGraph.mbarrierCausalityCompatible matching
      ((consumerMemoryGraph profile).wgmmaAwareBaseCausality barriers matching) := by
  intro object i j a b ha hb hbase
  have hlt := witness_base_forward profile barriers a b hbase
  have hca := control_history_positions object i a ha
  have hcb := control_history_positions object j b hb
  clear ha hb
  obtain ⟨rfl,ha⟩ := hca
  have hb := hcb.2
  clear hcb
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem witness_barrier_protocol (profile : MachineProfile) :
    (consumerMemoryGraph profile).FullCTABarrierRules geometry (consumerWitness profile).barriers := by
  constructor <;> intros <;> simp_all [witness_no_barrier_arrival profile,witness_no_barrier_return profile]

theorem witness_shuffle_protocol (profile : MachineProfile) :
    (consumerMemoryGraph profile).ShuffleRules geometry (consumerWitness profile).shuffles := by
  constructor <;> intros <;> simp_all [witness_no_shuffle profile]

theorem witness_mma_protocol (profile : MachineProfile) :
    (consumerMemoryGraph profile).Mma16816Protocol geometry (consumerWitness profile).mma := by
  constructor <;> intros <;> simp_all [witness_no_mma profile]

theorem witness_ldmatrix_protocol (profile : MachineProfile) :
    (consumerMemoryGraph profile).LdMatrixProtocol geometry (consumerWitness profile).ldMatrix := by
  constructor <;> intros <;> simp_all [witness_no_ldmatrix profile]

theorem witness_wgmma_protocol (profile : MachineProfile) :
    (consumerMemoryGraph profile).WgmmaProtocol (execution profile 0) (consumerWitness profile).wgmma
      (consumerWitness profile).wgmmaControls
      ((consumerWitness profile).cause (observedExecution profile 0 witnessValues)) := by
  constructor
  · constructor <;> intros <;> simp_all [witness_no_wgmma_issue profile]
  · constructor <;> intros <;> simp_all [witness_no_wgmma_control profile]
  · simp [ExecutionGraph.WgmmaResultRule,witness_no_wgmma_issue profile]

theorem consumer_all_candidate_constraints (profile : MachineProfile) :
    CandidateConstraints (observedExecution profile 0 witnessValues) (consumerWitness profile) := by
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _ (witness_no_placement profile)
      faultFree := ExecutionCandidate.complete_faultFree _ (actual_complete profile 0)
      ownership := witness_ownership profile
      programPoints := witness_program_identity profile
      asyncIdentities := witness_async_identities profile
      asyncSlots := witness_async_slots profile
      readsFromEndpoints := consumer_rf_endpoints profile
      coherenceEndpoints := consumer_co_endpoints profile
      scStructure := witness_sc_structure profile
      proxyFenceForms := ?_
      fullBarrierArrivals := ?_
      fullBarrierReturns := ?_
      barriers := witness_barrier_protocol profile
      mbarriers := consumer_mbarrier_protocol profile 0 witnessValues (consumerRF profile)
        (consumerCO profile) (fun _ _ => False)
      mbarrierSerialization := witness_mbarrier_serialization profile (consumerWitness profile).barriers
      bulkCompletion := consumer_bulk_completion_protocol profile 0 witnessValues (consumerRF profile)
        (consumerCO profile) (fun _ _ => False)
      copyMBarrierCompletion := witness_copy_mbarrier_protocol profile
      shuffles := witness_shuffle_protocol profile
      mma := witness_mma_protocol profile
      ldMatrix := witness_ldmatrix_protocol profile
      wgmma := witness_wgmma_protocol profile
      memory := constructed_consumer_memory_axioms profile (consumerWitness profile).barriers }
  · intro id point fence h
    change (consumerMemoryGraph profile).proxyFence? id = some (point,fence) at h
    rw [witness_no_proxy_getter] at h
    cases h
  · intro id point use h
    change (consumerMemoryGraph profile).barrierArrival? id = some (point,use) at h
    rw [witness_no_barrier_arrival] at h
    cases h
  · intro id point use h
    change (consumerMemoryGraph profile).barrierReturn? id = some (point,use) at h
    rw [witness_no_barrier_return] at h
    cases h

/- One actual first-success execution with all common witness fields, not
the complete paper model or universal arbitrary-oracle polling correctness. -/
theorem consumer_complete_component_execution (profile : MachineProfile) :
    ∃ e : ObservedExecution (kernel profile),
      e.execution.Complete ∧ ComponentConsistent e ∧
      ∀ i : Fin 8, e.observe ⟨2,i.val⟩ = .bits 0 :=
  ⟨observedExecution profile 0 witnessValues,actual_complete profile 0,
    ⟨consumerWitness profile,consumer_all_candidate_constraints profile⟩,constructed_consumer_output profile⟩

theorem consumer_constructive_descriptor_frame (profile : MachineProfile) (i : Fin 128) :
    (observedExecution profile 0 witnessValues).observe ⟨0,i.val⟩ = initialBytes ⟨0,i.val⟩ :=
  first_success_descriptor_frame profile 0 witnessValues (consumerRF profile) (consumerCO profile)
    (fun _ _ => False) (consumerWitness profile).barriers
    (constructed_consumer_memory_axioms profile (consumerWitness profile).barriers) i

#print axioms consumer_all_candidate_constraints
#print axioms consumer_complete_component_execution

end PTX.Tests.TmaConsumer
