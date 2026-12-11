import Common.Proof.Execution.Collectives.TmaRegisterBackingRules
import Common.Proof.Values.Integer16FrameRules
import Common.Proof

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
    | _ => none,fun _ => none⟩

/-- Existing fixture has no parameter aliases. Keep using the actual shared
input classifier while retaining its original ordinary descriptor/data path. -/
@[simp] theorem fixture_descriptor_input (issuer : ThreadId) (O : Oracle) (query : Nat)
    (raw : BitVec 64) :
    MachineState.readTensorMapInput memory issuer O query .generic raw=
      (MachineState.readTensorMap2D O query).map (fun map=>(map,query+1)):=
  MachineState.readTensorMapInput_ordinary memory issuer O query .generic raw (by rfl)

@[simp] theorem fixture_data_input (issuer : ThreadId) (O : Oracle) (query : Nat)
    (raw : BitVec 64) (size : Nat) (positive : 0<size) :
    MachineState.readMemoryBytes memory issuer O query .global raw size positive=
      (MachineState.readOracleBytes O query size positive).map (fun payload=>(payload,query+1)):=
  MachineState.readMemoryBytes_ordinary memory issuer O query .global raw size positive (by rfl)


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
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem zero8_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 8
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok zero8 := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 8 _ 8 ⟨.shared thread.cta,8⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem barrier_access_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 32
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok barrierAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 32 _ 8 ⟨.shared thread.cta,32⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem descriptor_access_valid :
    MachineState.makeMemoryAccess memory thread .generic 256
      ⟨128,by decide,fun i => .tensorMapFragment tile i⟩ 64 = .ok descriptorAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .generic 256 _ 64 ⟨.global 0,256⟩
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
  · simp [MachineState.evalTma2D,MachineState.readTensorMap2D,Except.map,oracle,state,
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
  simp [MachineState.evalTma2D,MachineState.readTensorMap2D,Except.map,sequenceOracle,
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
  rintro ⟨byte,hrf | hco | ⟨_,source,hrf,hco⟩⟩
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
    · obtain ⟨waitId,ax,ay,hcompleted,_,_,_,_,hsuffix⟩ := hbulk
      obtain ⟨issue,record,heffect,_,_,_,hwait,hacquire⟩ := hcompleted
      have wait_eq : waitId=10 := by
        rw [mbarrier_projection_unchanged] at hwait
        rcases actual_control_records waitId record hwait with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · cases hacquire
        · cases hacquire
        · cases hacquire
        · rfl
      have effect_before_wait : write<10 := by
        obtain ⟨point,issueRecord,event,hi,he,hidentity⟩ := heffect
        rw [async_issue_projection_unchanged] at hi
        have hkind := actual_event_ordinals profile write event he
        rcases actual_async_issues issue point issueRecord hi with
          ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
        all_goals
          cases ho : event.origin <;>
            simp [ho,EventOrigin.asyncIdentity?,dataIssue,descriptorIssue] at hidentity
          simp [ordinalShape,ho] at hkind
          omega
      rcases hsuffix with ⟨_,hbase⟩ | ⟨fence,event,he,hkind,_,_⟩
      · have forward := actual_base_forward profile barriers waitId write hbase
        omega
      · exact no_alias_fence_event profile fence event he hkind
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
  constructor <;> intros <;> simp_all [ExecutionGraph.PairedBarrierReturns,no_barrier_arrival profile,no_barrier_return profile]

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

@[simp] theorem consumer_descriptor_input (issuer : ThreadId) (O : Oracle) (query : Nat)
    (raw : BitVec 64) :
    MachineState.readTensorMapInput memory issuer O query .generic raw=
      (MachineState.readTensorMap2D O query).map (fun map=>(map,query+1)):=
  MachineState.readTensorMapInput_ordinary memory issuer O query .generic raw (by rfl)

@[simp] theorem consumer_data_input (issuer : ThreadId) (O : Oracle) (query : Nat)
    (raw : BitVec 64) (size : Nat) (positive : 0<size) :
    MachineState.readMemoryBytes memory issuer O query .global raw size positive=
      (MachineState.readOracleBytes O query size positive).map (fun payload=>(payload,query+1)):=
  MachineState.readMemoryBytes_ordinary memory issuer O query .global raw size positive (by rfl)

def oracle (value : BitVec 64) : Oracle :=
  fun q => if q = 2 then .scalar (.bits 64 value) else sequenceOracle q



theorem zero0_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok zero0 := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem zero8_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 8
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok zero8 := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 8 _ 8 ⟨.shared thread.cta,8⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem barrier_access_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 32
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok barrierAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 32 _ 8 ⟨.shared thread.cta,32⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem descriptor_access_valid :
    MachineState.makeMemoryAccess memory thread .generic 256
      ⟨128,by decide,fun i => .tensorMapFragment tile i⟩ 64 = .ok descriptorAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .generic 256 _ 64 ⟨.global 0,256⟩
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
  simp [MachineState.evalTma2D,MachineState.readTensorMap2D,Except.map,oracle,sequenceOracle,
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
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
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
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .global 0 _ 8 ⟨.global 0,0⟩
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
  simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.readOracle,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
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
    MachineState.operand,MachineState.requireTransferType,ScalarType.acceptsRegister,ScalarType.accepts,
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
      ⟨_,hwrite,rfl⟩,Or.inl ⟨_,hread,rfl⟩,
      Or.inl ⟨rfl,(g).po_into_wgmma_base barriers matching
        (wait_before_load profile value values rf co sc)⟩⟩
  exact Or.inl (Or.inr (Or.inl hb))

#print axioms actual_zero0_to_load
end GraphFacts

end PTX.Tests.TmaConsumer

/- First-success memory-law consequences. Actual read/write provenance,
computed copy/API causality and independently proved no-mixed races force
scalar/output zero and descriptor preservation. Arbitrary-oracle polling
correctness remains open here; a later section constructs the first-success
joint consistency witness and then generalizes actual polling control flow. -/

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
    (g).layoutAt id record.address = PTX.Tests.TmaDataExecution.reducedGraph.layoutAt id record.address := by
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
  · exact False.elim (consumer_no_from_read profile byte x y hfr.2)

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
  constructor <;> intros <;> simp_all [ExecutionGraph.PairedBarrierReturns,witness_no_barrier_arrival profile,witness_no_barrier_return profile]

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

namespace PTX.Tests.TmaConsumer
open PTX.Model PTX.Tests.TmaDataExecution

def waitRecord (success : Bool) : MBarrierOperation :=
  .wait ⟨.primary,.parity 0,success,none⟩
def waitResult (s : MachineState) (success : Bool) : MachineState :=
  (({s with query := s.query + 1, events := s.events++[controlEvent s.instruction .acquire (waitRecord success)]}).advance).write 0 (.predicate success)

theorem wait_eval_at_query (s : MachineState) (O : Oracle) (success : Bool)
    (answer : O s.query = .scalar (.predicate success)) :
    s.evalMBarrier geometry coord memory O waitSpec = .ok (waitResult s success) := by
  have hb := barrier_access_valid
  dsimp [thread] at hb
  simp [MachineState.evalMBarrier,waitSpec,pointer32,
    MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
    MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
    MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
    MachineState.pointerBits,MachineState.bits,MachineState.readOracle,answer,
    waitResult,waitRecord,controlEvent,barrierAddress,thread,MachineState.advance,
    MachineState.write,barrierAccess,hb,pure,bind,Except.bind,Except.pure]
  rfl

def pollOracle (failures : Nat) (value : BitVec 64) : Oracle := fun q =>
  if q = 0 then .tensorMap2D tile
  else if q ≤ failures then .scalar (.predicate false)
  else if q = failures+1 then .scalar (.predicate true)
  else if q = failures+2 then .scalar (.bits 64 value)
  else .scalar (.bits 32 99)

def failedWait (iteration : Nat) : Event SymbolicByte :=
  controlEvent (4+2*iteration) .acquire (waitRecord false)
def pollState (failures : Nat) : MachineState :=
  { afterTma with pc := 3, query := 1+failures, instruction := 4+2*failures, registers := (if failures = 0 then afterTma.registers else put afterTma.registers 0 (some (.predicate false))), events := afterTma.events++(List.range failures).map failedWait }

theorem poll_state_zero : pollState 0 = afterTma := by
  rfl

theorem poll_state_running (n : Nat) : (pollState n).status = .running := rfl

theorem failed_query (n i : Nat) (value : BitVec 64) (hi : i<n) :
    pollOracle n value (pollState i).query = .scalar (.predicate false) := by
  have hne : 1+i≠0 := by omega
  have hle : 1+i≤n := by omega
  simp [pollOracle,pollState,hne,hle]

theorem success_query (n : Nat) (value : BitVec 64) :
    pollOracle n value (pollState n).query = .scalar (.predicate true) := by
  have hne : 1+n≠0 := by omega
  have hgt : ¬1+n≤n := by omega
  simp [pollOracle,pollState,hne,hgt,Nat.add_comm]

theorem wait_false_branch (s : MachineState) (profile : MachineProfile) (O : Oracle)
    (hr : s.status = .running) :
    (waitResult s false).step geometry coord profile memory O
      ⟨some ⟨0,true⟩,.scalar (.branch 3)⟩ =
      { (waitResult s false).advance with pc := 3 } := by
  simp [MachineState.step,MachineState.predicate,waitResult,MachineState.write,put,
    MachineState.advance,hr,MachineState.evalOpcode,MachineState.evalScalar,
    pure,bind,Except.bind,Except.pure]

theorem wait_true_branch (s : MachineState) (profile : MachineProfile) (O : Oracle)
    (hr : s.status = .running) :
    (waitResult s true).step geometry coord profile memory O
      ⟨some ⟨0,true⟩,.scalar (.branch 3)⟩ = (waitResult s true).advance := by
  simp [MachineState.step,MachineState.predicate,waitResult,MachineState.write,put,
    MachineState.advance,hr]

theorem failed_iteration_state (i : Nat) :
    { (waitResult (pollState i) false).advance with pc := 3 } = pollState (i+1) := by
  have emptyBacking : afterTma.integer16Backing 0=none := rfl
  cases i with
  | zero => rfl
  | succ i =>
    simp [waitResult,pollState,emptyBacking,MachineState.advance,MachineState.write,put,
      List.range_succ,List.map_append,List.map_singleton,List.append_assoc,
      failedWait,Nat.mul_add,Nat.add_assoc]
    funext reg
    by_cases h : reg = 0 <;> simp [put,h]

theorem initialize_any_oracle (O : Oracle) :
    state.evalMBarrier geometry coord memory O initializeSpec = .ok afterInit := by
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

theorem arrive_any_oracle (O : Oracle) :
    afterInit.evalMBarrier geometry coord memory O arriveSpec = .ok afterArrive := by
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

theorem zero_elements_any_oracle (O : Oracle) (s : MachineState) :
    s.tma2DElements geometry coord memory O spec tile (-2) 0 0 =
      .ok (s.query+1,zeroData s.instruction) := by
  have h0 := zero0_valid
  have h8 := zero8_valid
  dsimp [thread] at h0 h8
  simp [MachineState.tma2DElements,MachineState.tmaElementStep,List.foldlM_cons,List.foldlM_nil,
    List.range_succ,tile,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,
    TensorMap2D.sourceByte,TensorMap2D.sharedByte,swizzle16,Swizzle16Mode.sourceMask,
    spec,h0,h8,zeroData,pure,bind,Except.bind,Except.pure]
  rfl

theorem tma_any_oracle (O : Oracle) (hmap : O 0 = .tensorMap2D tile) :
    afterArrive.evalTma2D geometry coord memory O spec = .ok afterTma := by
  have he := zero_elements_any_oracle O afterArrive
  dsimp [afterArrive,afterInit,state,MachineState.initial,MachineState.advance,spec,tile] at he
  have hb := barrier_access_valid
  have hd := descriptor_access_valid
  dsimp [thread,tile] at hb hd
  simp [MachineState.evalTma2D,MachineState.readTensorMap2D,Except.map,hmap,
    afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
    spec,tile,TensorElementType.transportSupported,TensorElementType.bytes,TensorMap2D.valid,
    MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,MachineState.bits,
    MachineState.mbarrierAddress,MachineState.tensorMapRead,MBarrierInstruction.targetOwnerValid,
    barrierAccess,descriptorAccess,hb,hd,he,afterTma,descriptorEvent,barrierAddress,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem run_three_any_oracle (profile : MachineProfile) (O : Oracle)
    (hmap : O 0 = .tensorMap2D tile) :
    MachineState.run program geometry coord profile memory O 3 = afterTma := by
  change MachineState.tick program geometry coord profile memory O
    (MachineState.tick program geometry coord profile memory O
      (MachineState.tick program geometry coord profile memory O state)) = afterTma
  have h1 : MachineState.tick program geometry coord profile memory O state = afterInit := by
    change state.step geometry coord profile memory O ⟨none,.mbarrier initializeSpec⟩ = afterInit
    simp only [MachineState.step,MachineState.evalOpcode,initialize_any_oracle O]
    rfl
  rw [h1]
  have h2 : MachineState.tick program geometry coord profile memory O afterInit = afterArrive := by
    change afterInit.step geometry coord profile memory O ⟨none,.mbarrier arriveSpec⟩ = afterArrive
    simp only [MachineState.step,MachineState.evalOpcode,arrive_any_oracle O]
    rfl
  rw [h2]
  change afterArrive.step geometry coord profile memory O ⟨none,.tma2D spec⟩ = afterTma
  simp only [MachineState.step,MachineState.evalOpcode,tma_any_oracle O hmap]
  rfl

theorem poll_tick_wait (profile : MachineProfile) (O : Oracle) (i : Nat) (success : Bool)
    (answer : O (pollState i).query = .scalar (.predicate success)) :
    MachineState.tick program geometry coord profile memory O (pollState i) =
      waitResult (pollState i) success := by
  change (pollState i).step geometry coord profile memory O ⟨none,.mbarrier waitSpec⟩ = _
  simp only [MachineState.step,poll_state_running,MachineState.evalOpcode,wait_eval_at_query _ O success answer]

theorem poll_tick_branch (profile : MachineProfile) (O : Oracle) (i : Nat) (success : Bool) :
    MachineState.tick program geometry coord profile memory O (waitResult (pollState i) success) =
      (waitResult (pollState i) success).step geometry coord profile memory O
        ⟨some ⟨0,true⟩,.scalar (.branch 3)⟩ := by
  rfl

theorem run_failed_prefix (profile : MachineProfile) (n i : Nat) (value : BitVec 64) (hi : i≤n) :
    MachineState.run program geometry coord profile memory (pollOracle n value) (3+2*i) =
      pollState i := by
  induction i with
  | zero =>
    simpa [poll_state_zero] using run_three_any_oracle profile (pollOracle n value) (by simp [pollOracle])
  | succ i ih =>
    have hprev := ih (by omega)
    have heq : 3+2*(i+1) = (3+2*i)+1+1 := by omega
    rw [heq]
    change MachineState.tick program geometry coord profile memory (pollOracle n value)
      (MachineState.tick program geometry coord profile memory (pollOracle n value)
        (MachineState.run program geometry coord profile memory (pollOracle n value) (3+2*i))) = _
    rw [hprev,poll_tick_wait profile _ i false (failed_query n i value (by omega))]
    rw [poll_tick_branch,wait_false_branch _ profile _ (poll_state_running i),failed_iteration_state]

theorem run_final_wait (profile : MachineProfile) (n : Nat) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (pollOracle n value) (4+2*n) =
      waitResult (pollState n) true := by
  have heq : 4+2*n = (3+2*n)+1 := by omega
  rw [heq]
  change MachineState.tick program geometry coord profile memory (pollOracle n value)
    (MachineState.run program geometry coord profile memory (pollOracle n value) (3+2*n)) = _
  rw [run_failed_prefix profile n n value (by omega)]
  exact poll_tick_wait profile _ n true (success_query n value)

def reachedLoadState (n : Nat) : MachineState := (waitResult (pollState n) true).advance

theorem run_reaches_load (profile : MachineProfile) (n : Nat) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (pollOracle n value) (5+2*n) =
      reachedLoadState n := by
  have heq : 5+2*n = (4+2*n)+1 := by omega
  rw [heq]
  change MachineState.tick program geometry coord profile memory (pollOracle n value)
    (MachineState.run program geometry coord profile memory (pollOracle n value) (4+2*n)) = _
  rw [run_final_wait,poll_tick_branch,wait_true_branch _ profile _ (poll_state_running n)]
  rfl

theorem reached_load_pc (n : Nat) : (reachedLoadState n).pc = 5 := rfl
theorem reached_load_query (n : Nat) : (reachedLoadState n).query = n+2 := by
  dsimp [reachedLoadState,waitResult,pollState,MachineState.advance,MachineState.write]
  omega
theorem reached_load_instruction (n : Nat) : (reachedLoadState n).instruction = 6+2*n := by
  dsimp [reachedLoadState,waitResult,pollState,MachineState.advance,MachineState.write]
  omega

#print axioms run_failed_prefix
#print axioms run_reaches_load

def polledLoadEvent (instruction : Nat) (value : BitVec 64) : Event SymbolicByte :=
  ⟨.program ⟨thread,instruction,0,0⟩,
    .memory ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (readAccess value),none⟩⟩
def polledStoreEvent (instruction : Nat) (value : BitVec 64) : Event SymbolicByte :=
  ⟨.program ⟨thread,instruction,0,0⟩,
    .memory ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (outputAccess value)⟩⟩
def polledLoadResult (s : MachineState) (value : BitVec 64) : MachineState :=
  (({s with query := s.query+1, events := s.events++[polledLoadEvent s.instruction value]}).advance).write 1 (.bits 64 value)
def polledStoreResult (s : MachineState) (value : BitVec 64) : MachineState :=
  {s with events := s.events++[polledStoreEvent s.instruction value]}.advance

theorem polled_load_eval (s : MachineState) (O : Oracle) (value : BitVec 64)
    (answer : O s.query = .scalar (.bits 64 value)) :
    s.evalLoad geometry coord memory O loadSpec = .ok (polledLoadResult s value) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 value) =
      some ⟨8,by decide,integerBytes 8 value⟩ := rfl
  have ha := read_access_valid value
  dsimp [thread] at ha
  simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.readOracle,answer,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
    he,IntegerWidth.bits,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,polledLoadResult,polledLoadEvent,thread,
    readAccess,ha,MachineState.emitMemory,MachineState.write,MachineState.advance,Except.mapError,
    pure,bind,Except.bind,Except.pure]
  try rfl

theorem polled_store_eval (s : MachineState) (value : BitVec 64)
    (reg : s.registers 1 = some (.bits 64 value)) :
    s.evalStore geometry coord memory storeSpec = .ok (polledStoreResult s value) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 value) =
      some ⟨8,by decide,integerBytes 8 value⟩ := rfl
  have ha := output_access_valid value
  dsimp [thread] at ha
  simp [MachineState.evalStore,storeSpec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,reg,MachineState.requireTransferType,ScalarType.acceptsRegister,ScalarType.accepts,
    he,IntegerWidth.bits,ordinaryMemorySemanticsIn,ordinaryStoreWritable,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,polledStoreResult,polledStoreEvent,
    outputAccess,thread,ha,MachineState.emitMemory,pure,bind,Except.bind,Except.pure]
  rfl

def polledAfterLoad (n : Nat) (value : BitVec 64) : MachineState :=
  polledLoadResult (reachedLoadState n) value
def polledAfterStore (n : Nat) (value : BitVec 64) : MachineState :=
  polledStoreResult (polledAfterLoad n value) value

theorem run_polled_load (profile : MachineProfile) (n : Nat) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (pollOracle n value) (6+2*n) =
      polledAfterLoad n value := by
  have heq : 6+2*n = (5+2*n)+1 := by omega
  rw [heq]
  change MachineState.tick program geometry coord profile memory (pollOracle n value)
    (MachineState.run program geometry coord profile memory (pollOracle n value) (5+2*n)) = _
  rw [run_reaches_load]
  change (reachedLoadState n).step geometry coord profile memory (pollOracle n value)
    ⟨none,.load loadSpec⟩ = _
  have hq : pollOracle n value (reachedLoadState n).query = .scalar (.bits 64 value) := by
    rw [reached_load_query]
    have hn0 : n+2≠0 := by omega
    have hn : ¬n+2≤n := by omega
    have hn1 : n+2≠n+1 := by omega
    simp [pollOracle,hn0,hn,hn1]
  simp only [MachineState.step,MachineState.evalOpcode,polled_load_eval _ _ value hq]
  rfl

theorem run_polled_store (profile : MachineProfile) (n : Nat) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (pollOracle n value) (7+2*n) =
      polledAfterStore n value := by
  have heq : 7+2*n = (6+2*n)+1 := by omega
  rw [heq]
  change MachineState.tick program geometry coord profile memory (pollOracle n value)
    (MachineState.run program geometry coord profile memory (pollOracle n value) (6+2*n)) = _
  rw [run_polled_load]
  change (polledAfterLoad n value).step geometry coord profile memory (pollOracle n value)
    ⟨none,.store storeSpec⟩ = _
  have hr : (polledAfterLoad n value).registers 1 = some (.bits 64 value) := by
    simp [polledAfterLoad,polledLoadResult,MachineState.write,put]
  simp only [MachineState.step,MachineState.evalOpcode,polled_store_eval _ value hr]
  rfl

theorem run_polled_exit (profile : MachineProfile) (n : Nat) (value : BitVec 64) :
    (MachineState.run program geometry coord profile memory (pollOracle n value) (8+2*n)).status = .exited := by
  have heq : 8+2*n = (7+2*n)+1 := by omega
  rw [heq]
  change (MachineState.tick program geometry coord profile memory (pollOracle n value)
    (MachineState.run program geometry coord profile memory (pollOracle n value) (7+2*n))).status = _
  rw [run_polled_store]
  change ((polledAfterStore n value).step geometry coord profile memory (pollOracle n value)
    ⟨none,.scalar .exit⟩).status = _
  rfl

def pollingExecution (profile : MachineProfile) (n : Nat) (value : BitVec 64) :
    ExecutionCandidate (kernel profile) :=
  ⟨fun _ => pollOracle n value,fun _ => 8+2*n⟩

theorem arbitrary_finite_polling_complete (profile : MachineProfile) (n : Nat) (value : BitVec 64) :
    (pollingExecution profile n value).Complete := by
  intro t
  have ht := only_thread t
  subst t
  exact run_polled_exit profile n value

theorem reached_load_has_actual_success (n : Nat) :
    controlEvent (4+2*n) .acquire (waitRecord true) ∈ (reachedLoadState n).events := by
  simp [reachedLoadState,waitResult,pollState,MachineState.advance,MachineState.write]

theorem reached_load_has_each_failed_wait (n i : Nat) (hi : i<n) :
    failedWait i ∈ (reachedLoadState n).events := by
  have hm : failedWait i ∈ (List.range n).map failedWait :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  simp only [reachedLoadState,waitResult,pollState,MachineState.advance,MachineState.write]
  exact List.mem_append_left _ (List.mem_append_right _ hm)

#print axioms arbitrary_finite_polling_complete
#print axioms reached_load_has_actual_success

theorem wait_eval_total (s : MachineState) (O : Oracle) :
    s.evalMBarrier geometry coord memory O waitSpec =
      match O s.query with
      | .scalar (.predicate success) => .ok (waitResult s success)
      | _ => .error .oracleType := by
  cases h : O s.query with
  | scalar value =>
    cases value with
    | predicate success => exact wait_eval_at_query s O success h
    | bits width value | real format value | packedReal format lanes values =>
      have hb := barrier_access_valid
      dsimp [thread] at hb
      simp [MachineState.evalMBarrier,waitSpec,pointer32,
        MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
        MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
        MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
        MachineState.pointerBits,MachineState.bits,MachineState.readOracle,h,thread,
        barrierAccess,hb,pure,bind,Except.bind,Except.pure]
      first | rfl | (intro hfalse; cases hfalse)
  | tensorMap2D map | bytes size payload | permutation size order =>
    have hb := barrier_access_valid
    dsimp [thread] at hb
    simp [MachineState.evalMBarrier,waitSpec,pointer32,
      MBarrierInstruction.formValid,MBarrierInstruction.tokenTargetValid,
      MBarrierInstruction.targetOwnerValid,MBarrierRecord.qualifiersValid,
      MachineState.mbarrierAddress,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,MachineState.bits,MachineState.readOracle,h,thread,
      barrierAccess,hb,pure,bind,Except.bind,Except.pure]
    first | rfl | (intro hfalse; cases hfalse)

theorem load_eval_total (s : MachineState) (O : Oracle) :
    (∃ value : BitVec 64, O s.query = .scalar (.bits 64 value) ∧
      s.evalLoad geometry coord memory O loadSpec = .ok (polledLoadResult s value)) ∨
      s.evalLoad geometry coord memory O loadSpec = .error .oracleType := by
  cases h : O s.query with
  | scalar value =>
    cases value with
    | bits width value =>
      by_cases hw : width = 64
      · subst width
        exact Or.inl ⟨value,rfl,polled_load_eval s O value h⟩
      · right
        simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
          MachineState.operand,MachineState.readOracle,h,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
          IntegerWidth.bits,hw,Except.mapError,pure,bind,Except.bind,Except.pure]
    | predicate value | real format value | packedReal format lanes values =>
      right
      simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
        MachineState.operand,MachineState.readOracle,h,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
        IntegerWidth.bits,Except.mapError,pure,bind,Except.bind,Except.pure]
  | tensorMap2D map | bytes size payload | permutation size order =>
    right
    simp [MachineState.evalLoad,MachineState.readLoadValue,MachineState.loadNextQuery,MachineState.inputNextQuery,AddressModel.entryParameterAddress,loadSpec,MachineState.memoryPointer,MachineState.pointerBits,
      MachineState.operand,MachineState.readOracle,h,MachineState.requireLoadType,MachineState.requireType,ScalarType.accepts,
      IntegerWidth.bits,Except.mapError,pure,bind,Except.bind,Except.pure]

def polledExitedState (n : Nat) (value : BitVec 64) : MachineState :=
  { (polledAfterStore n value).advance with status := .exited, events := (polledAfterStore n value).events++
        [⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩] }

def PollingControlShape (s : MachineState) : Prop :=
  s = state ∨ s = afterInit ∨ s = afterArrive ∨
  (∃ n, s = pollState n) ∨
  (∃ n b, s = waitResult (pollState n) b) ∨
  (∃ n, s = reachedLoadState n) ∨
  (∃ n v, s = polledAfterLoad n v) ∨
  (∃ n v, s = polledAfterStore n v) ∨
  (∃ n v, s = polledExitedState n v) ∨
  (∃ fault, s.status = .fault fault)

theorem exited_state_status (n : Nat) (v : BitVec 64) :
    (polledExitedState n v).status = .exited := rfl
theorem exited_state_pc (n : Nat) (v : BitVec 64) :
    (polledExitedState n v).pc = 8 := rfl

theorem actual_exit_state (profile : MachineProfile) (O : Oracle) (n : Nat) (v : BitVec 64) :
    MachineState.tick program geometry coord profile memory O (polledAfterStore n v) =
      polledExitedState n v := by
  change (polledAfterStore n v).step geometry coord profile memory O ⟨none,.scalar .exit⟩ = _
  have hs : (polledAfterStore n v).status = .running := rfl
  have hi : (polledAfterStore n v).instruction = 8+2*n := by
    dsimp [polledAfterStore,polledStoreResult,polledAfterLoad,polledLoadResult,
      reachedLoadState,waitResult,pollState,MachineState.advance,MachineState.write]
    omega
  simp only [MachineState.step,hs,MachineState.evalOpcode,MachineState.evalScalar]
  simp [polledExitedState,hi,thread,pure,Except.pure,MachineState.advance]

#print axioms wait_eval_total
#print axioms load_eval_total

theorem poll_tick_outcomes (profile : MachineProfile) (O : Oracle) (n : Nat) :
    (∃ b, MachineState.tick program geometry coord profile memory O (pollState n) =
      waitResult (pollState n) b) ∨
    (MachineState.tick program geometry coord profile memory O (pollState n)).status = .fault .oracleType := by
  change (∃ b, (pollState n).step geometry coord profile memory O ⟨none,.mbarrier waitSpec⟩ =
      waitResult (pollState n) b) ∨
    ((pollState n).step geometry coord profile memory O ⟨none,.mbarrier waitSpec⟩).status = _
  simp only [MachineState.step,poll_state_running,MachineState.evalOpcode,wait_eval_total]
  cases h : O (pollState n).query with
  | scalar val => cases val with
    | predicate b => exact Or.inl ⟨b,rfl⟩
    | bits _ _ | real _ _ | packedReal _ _ _ => exact Or.inr rfl
  | tensorMap2D _ | bytes _ _ | permutation _ _ => exact Or.inr rfl

theorem load_tick_outcomes (profile : MachineProfile) (O : Oracle) (n : Nat) :
    (∃ v, MachineState.tick program geometry coord profile memory O (reachedLoadState n) =
      polledAfterLoad n v) ∨
    (MachineState.tick program geometry coord profile memory O (reachedLoadState n)).status = .fault .oracleType := by
  change (∃ v, (reachedLoadState n).step geometry coord profile memory O ⟨none,.load loadSpec⟩ =
      polledAfterLoad n v) ∨
    ((reachedLoadState n).step geometry coord profile memory O ⟨none,.load loadSpec⟩).status = _
  rcases load_eval_total (reachedLoadState n) O with ⟨v,_,he⟩ | he
  · left
    refine ⟨v,?_⟩
    simp only [MachineState.step,MachineState.evalOpcode,he]
    rfl
  · right
    simp only [MachineState.step,MachineState.evalOpcode,he]
    rfl

theorem store_tick_state (profile : MachineProfile) (O : Oracle) (n : Nat) (v : BitVec 64) :
    MachineState.tick program geometry coord profile memory O (polledAfterLoad n v) =
      polledAfterStore n v := by
  change (polledAfterLoad n v).step geometry coord profile memory O ⟨none,.store storeSpec⟩ = _
  have hr : (polledAfterLoad n v).registers 1 = some (.bits 64 v) := by
    simp [polledAfterLoad,polledLoadResult,MachineState.write,put]
  simp only [MachineState.step,MachineState.evalOpcode,polled_store_eval _ v hr]
  rfl

theorem polling_control_tick (profile : MachineProfile) (O : Oracle)
    (hmap : O 0 = .tensorMap2D tile) (s : MachineState) (shape : PollingControlShape s) :
    PollingControlShape (MachineState.tick program geometry coord profile memory O s) := by
  unfold PollingControlShape at shape ⊢
  rcases shape with h | h | h | ⟨n,h⟩ | ⟨n,b,h⟩ | ⟨n,h⟩ | ⟨n,v,h⟩ | ⟨n,v,h⟩ | ⟨n,v,h⟩ | ⟨fault,h⟩
  · subst s
    have he : MachineState.tick program geometry coord profile memory O state = afterInit := by
      change state.step geometry coord profile memory O ⟨none,.mbarrier initializeSpec⟩ = afterInit
      simp only [MachineState.step,MachineState.evalOpcode,initialize_any_oracle O]
      rfl
    rw [he]
    exact Or.inr (Or.inl rfl)
  · subst s
    have he : MachineState.tick program geometry coord profile memory O afterInit = afterArrive := by
      change afterInit.step geometry coord profile memory O ⟨none,.mbarrier arriveSpec⟩ = afterArrive
      simp only [MachineState.step,MachineState.evalOpcode,arrive_any_oracle O]
      rfl
    rw [he]
    exact Or.inr (Or.inr (Or.inl rfl))
  · subst s
    have he : MachineState.tick program geometry coord profile memory O afterArrive = afterTma := by
      change afterArrive.step geometry coord profile memory O ⟨none,.tma2D spec⟩ = afterTma
      simp only [MachineState.step,MachineState.evalOpcode,tma_any_oracle O hmap]
      rfl
    rw [he]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,rfl⟩)))
  · subst s
    rcases poll_tick_outcomes profile O n with ⟨b,he⟩ | he
    · rw [he]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,b,rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.oracleType,he⟩))))))))
  · subst s
    rw [poll_tick_branch]
    cases b with
    | false =>
      rw [wait_false_branch _ profile O (poll_state_running n),failed_iteration_state]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n+1,rfl⟩)))
    | true =>
      rw [wait_true_branch _ profile O (poll_state_running n)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,rfl⟩)))))
  · subst s
    rcases load_tick_outcomes profile O n with ⟨v,he⟩ | he
    · rw [he]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,v,rfl⟩)))) ))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.oracleType,he⟩))))))))
  · subst s
    rw [store_tick_state]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,v,rfl⟩)))))))
  · subst s
    rw [actual_exit_state]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,v,rfl⟩))))))))
  · subst s
    rw [MachineState.tick_exited _ _ _ _ _ _ _ (exited_state_status n v)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,v,rfl⟩))))))))
  · have he : MachineState.tick program geometry coord profile memory O s = s := by
      simp [MachineState.tick,h]
    rw [he]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fault,h⟩))))))))

theorem arbitrary_oracle_control_shape (profile : MachineProfile) (O : Oracle)
    (hmap : O 0 = .tensorMap2D tile) (steps : Nat) :
    PollingControlShape (MachineState.run program geometry coord profile memory O steps) := by
  induction steps with
  | zero => exact Or.inl rfl
  | succ steps ih => exact polling_control_tick profile O hmap _ ih

theorem complete_run_has_polled_exit (profile : MachineProfile) (O : Oracle)
    (hmap : O 0 = .tensorMap2D tile) (steps : Nat)
    (complete : (MachineState.run program geometry coord profile memory O steps).status = .exited) :
    ∃ n v, MachineState.run program geometry coord profile memory O steps = polledExitedState n v := by
  have shape := arbitrary_oracle_control_shape profile O hmap steps
  unfold PollingControlShape at shape
  rcases shape with h | h | h | ⟨n,h⟩ | ⟨n,b,h⟩ | ⟨n,h⟩ | ⟨n,v,h⟩ | ⟨n,v,h⟩ | ⟨n,v,h⟩ | ⟨fault,h⟩
  all_goals try { rw [h] at complete; cases complete }
  · exact ⟨n,v,h⟩

#print axioms arbitrary_oracle_control_shape
#print axioms complete_run_has_polled_exit

def polledRawEvents (n : Nat) (value : BitVec 64) : List (Event SymbolicByte) :=
  afterTma.events ++ (List.range n).map failedWait ++
    [controlEvent (4+2*n) .acquire (waitRecord true),
     polledLoadEvent (6+2*n) value,polledStoreEvent (7+2*n) value,
     ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩]

theorem polled_exited_events (n : Nat) (value : BitVec 64) :
    (polledExitedState n value).events = polledRawEvents n value := by
  have hload : (reachedLoadState n).instruction = 6+2*n := reached_load_instruction n
  have hstore : (polledAfterLoad n value).instruction = 7+2*n := by
    dsimp [polledAfterLoad,polledLoadResult,MachineState.advance,MachineState.write]
    rw [hload]
    omega
  change ((polledAfterLoad n value).events++
    [polledStoreEvent (polledAfterLoad n value).instruction value])++
    [⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩] = _
  rw [hstore]
  change (((reachedLoadState n).events++
    [polledLoadEvent (reachedLoadState n).instruction value])++
    [polledStoreEvent (7+2*n) value])++
    [⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩] = _
  rw [hload]
  change (((afterTma.events++(List.range n).map failedWait)++
    [controlEvent (4+2*n) .acquire (waitRecord true)])++
    [polledLoadEvent (6+2*n) value])++[polledStoreEvent (7+2*n) value]++
    [⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩] = _
  simp [polledRawEvents,List.append_assoc]

theorem polled_raw_length (n : Nat) (value : BitVec 64) :
    (polledRawEvents n value).length = 13+n := by
  have hlen : afterTma.events.length = 9 := by decide
  simp only [polledRawEvents,List.length_append,List.length_map,List.length_range,hlen,
    List.length_cons,List.length_nil]
  omega

theorem complete_run_event_normal_form (profile : MachineProfile) (O : Oracle)
    (hmap : O 0 = .tensorMap2D tile) (steps : Nat)
    (complete : (MachineState.run program geometry coord profile memory O steps).status = .exited) :
    ∃ n v, (MachineState.run program geometry coord profile memory O steps).events =
      polledRawEvents n v := by
  obtain ⟨n,v,he⟩ := complete_run_has_polled_exit profile O hmap steps complete
  exact ⟨n,v,congrArg MachineState.events he |>.trans (polled_exited_events n v)⟩

theorem complete_candidate_event_normal_form (profile : MachineProfile)
    (e : ExecutionCandidate (kernel profile))
    (hmap : e.oracle coord 0 = .tensorMap2D tile) (complete : e.Complete) :
    ∃ n v, e.events = polledRawEvents n v := by
  obtain ⟨n,v,he⟩ := complete_run_event_normal_form profile (e.oracle coord) hmap (e.steps coord)
    (complete coord)
  refine ⟨n,v,?_⟩
  change geometry.threadCoords.flatMap (fun t : ThreadCoord geometry =>
    (MachineState.run program geometry t profile memory (e.oracle t) (e.steps t)).events) = _
  have ht : geometry.threadCoords = [coord] := rfl
  rw [ht,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (MachineState.run program geometry coord profile memory (e.oracle coord) (e.steps coord)).events = _
  exact he

theorem arbitrary_complete_run_has_success_event (profile : MachineProfile) (O : Oracle)
    (hmap : O 0 = .tensorMap2D tile) (steps : Nat)
    (complete : (MachineState.run program geometry coord profile memory O steps).status = .exited) :
    ∃ n, controlEvent (4+2*n) .acquire (waitRecord true) ∈
      (MachineState.run program geometry coord profile memory O steps).events := by
  obtain ⟨n,v,he⟩ := complete_run_event_normal_form profile O hmap steps complete
  refine ⟨n,?_⟩
  rw [he]
  simp [polledRawEvents]

#print axioms complete_candidate_event_normal_form
#print axioms arbitrary_complete_run_has_success_event

theorem run_polled_exit_state (profile : MachineProfile) (n : Nat) (value : BitVec 64) :
    MachineState.run program geometry coord profile memory (pollOracle n value) (8+2*n) =
      polledExitedState n value := by
  have heq : 8+2*n = (7+2*n)+1 := by omega
  rw [heq]
  change MachineState.tick program geometry coord profile memory (pollOracle n value)
    (MachineState.run program geometry coord profile memory (pollOracle n value) (7+2*n)) = _
  rw [run_polled_store]
  exact actual_exit_state profile _ n value

theorem polling_thread_events (profile : MachineProfile) (n : Nat) (value : BitVec 64)
    (t : ThreadCoord geometry) :
    (pollingExecution profile n value).threadEvents t = polledRawEvents n value := by
  have ht := only_thread t
  subst t
  change (MachineState.run program geometry coord profile memory (pollOracle n value) (8+2*n)).events = _
  rw [run_polled_exit_state,polled_exited_events]

theorem polling_execution_events (profile : MachineProfile) (n : Nat) (value : BitVec 64) :
    (pollingExecution profile n value).events = polledRawEvents n value := by
  change geometry.threadCoords.flatMap
    (fun t : ThreadCoord geometry => (pollingExecution profile n value).threadEvents t) = _
  have ht : geometry.threadCoords = [coord] := rfl
  rw [ht]
  simp [polling_thread_events]

#print axioms polling_execution_events

end PTX.Tests.TmaConsumer

namespace PTX.Tests.TmaConsumer
open PTX.Model PTX.Tests.TmaDataExecution

def commonTmaPrefix : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++afterTma.events

def pollingObservedExecution (profile : MachineProfile) (n : Nat) (value : BitVec 64)
    (values : PhysicalByte → SymbolicByte) : ObservedExecution (kernel profile) :=
  ⟨pollingExecution profile n value,observationDomain,values⟩
def pollingPrefix (n : Nat) (value : BitVec 64) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++polledRawEvents n value++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]
noncomputable def pollingGraph (profile : MachineProfile) (n : Nat) (value : BitVec 64)
    (values : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ExecutionGraph SymbolicByte :=
  (pollingObservedExecution profile n value values).toGraph rf co sc

theorem polling_observed_events (profile : MachineProfile) (n : Nat) (value : BitVec 64)
    (values : PhysicalByte → SymbolicByte) :
    (pollingObservedExecution profile n value values).events =
      pollingPrefix n value++observationSites.map
        (fun site => observerEvent geometry.launch site (values site.physical)) := by
  simp only [ObservedExecution.events,ObservedExecution.observerEvents,pollingObservedExecution]
  rw [polling_execution_events]
  rfl

theorem polling_prefix_length (n : Nat) (value : BitVec 64) :
    (pollingPrefix n value).length = 15+n := by
  simp only [pollingPrefix,List.length_append,List.length_cons,List.length_nil,polled_raw_length]
  omega

theorem polling_prefix_split (n : Nat) (value : BitVec 64) :
    pollingPrefix n value =
      commonTmaPrefix++
      (List.range n).map failedWait ++
      [controlEvent (4+2*n) .acquire (waitRecord true),
       polledLoadEvent (6+2*n) value,polledStoreEvent (7+2*n) value,
       ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩,
       ⟨.boundary geometry.launch,.boundary .kernelEnd⟩] := by
  simp [pollingPrefix,polledRawEvents,commonTmaPrefix,List.append_assoc]

theorem common_tma_prefix_length :
    commonTmaPrefix.length = 10 := by
  decide

section PollingGraphFacts
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "pg" => pollingGraph profile n value values rf co sc

theorem polling_prefix_event (id : Nat) (hi : id < 15+n) :
    (pg).event? id = (pollingPrefix n value)[id]? := by
  change (pollingObservedExecution profile n value values).events[id]? = _
  rw [polling_observed_events]
  apply List.getElem?_append_left
  rw [polling_prefix_length]
  exact hi

theorem polling_common_prefix (id : Nat) (hi : id<10) :
    (pg).event? id =
      commonTmaPrefix[id]? := by
  rw [polling_prefix_event profile n value values rf co sc id (by omega),polling_prefix_split]
  rw [List.getElem?_append_left (by simpa only [List.length_append,List.length_map,
    List.length_range,common_tma_prefix_length] using (show id<10+n by omega))]
  exact List.getElem?_append_left (by simpa only [common_tma_prefix_length] using hi)

theorem polling_tail_event (i : Nat) :
    (pg).event? (10+n+i) =
      ([controlEvent (4+2*n) .acquire (waitRecord true),
       polledLoadEvent (6+2*n) value,polledStoreEvent (7+2*n) value,
       ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩,
       ⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++
       observationSites.map (fun site => observerEvent geometry.launch site (values site.physical)))[i]? := by
  change (pollingObservedExecution profile n value values).events[10+n+i]? = _
  rw [polling_observed_events,polling_prefix_split]
  rw [List.append_assoc (commonTmaPrefix++(List.range n).map failedWait)]
  have hl : (commonTmaPrefix++
      (List.range n).map failedWait).length = 10+n := by
    simp only [List.length_append,List.length_map,List.length_range,common_tma_prefix_length]
  rw [List.getElem?_append_right (by rw [hl]; omega)]
  rw [hl]
  simp only [Nat.add_sub_cancel_left]

end PollingGraphFacts

def delayedLife (n index : Nat) : MBarrierLife :=
  if index = 0 then lifeAt 0
  else if index = 1 then lifeAt 1
  else if index  ≤  n+2 then lifeAt 2 else lifeAt 3

def delayedMatching (n : Nat) : MBarrierMatching :=
  ⟨fun object => if object = barrierObject then
      [2,3]++(List.range n).map (10+·)++[9,10+n] else [],
    fun object index => if object = barrierObject then delayedLife n index
      else MBarrierLife.initial,
    fun _ => 0⟩

theorem delayed_initial_state (n : Nat) : delayedLife n 0 = lifeAt 0 := by
  simp [delayedLife]
theorem delayed_arrived_state (n : Nat) : delayedLife n 2 = lifeAt 2 := by
  simp [delayedLife]
theorem delayed_before_complete_state (n : Nat) : delayedLife n (n+2) = lifeAt 2 := by
  have h0 : n+2≠0 := by omega
  have h1 : n+2≠1 := by omega
  simp [delayedLife,h0,h1]
theorem delayed_after_complete_state (n : Nat) : delayedLife n (n+3) = lifeAt 3 := by
  have h0 : n+3≠0 := by omega
  have h1 : n+3≠1 := by omega
  have hn : ¬n+3 ≤ n+2 := by omega
  simp [delayedLife,h0,h1,hn]
theorem failed_wait_keeps_pending_phase :
    (lifeAt 2).apply 0 (waitRecord false) = .ok (lifeAt 2) := rfl

section PollingCompletionFacts
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "pg" => pollingGraph profile n value values rf co sc

theorem polling_failed_event (i : Nat) (hi : i< n) :
    (pg).event? (10+i) = some (failedWait i) := by
  rw [polling_prefix_event profile n value values rf co sc (10+i) (by omega),polling_prefix_split]
  rw [List.getElem?_append_left (by simp only [List.length_append,
    common_tma_prefix_length,List.length_map,List.length_range]; omega)]
  rw [List.getElem?_append_right (by rw [common_tma_prefix_length]; omega)]
  simp [common_tma_prefix_length,List.getElem?_map,List.getElem?_range,hi]

theorem polling_success_event :
    (pg).event? (10+n) = some (controlEvent (4+2*n) .acquire (waitRecord true)) := by
  have h := polling_tail_event profile n value values rf co sc 0
  simpa using h

theorem polling_load_event :
    (pg).event? (11+n) = some (polledLoadEvent (6+2*n) value) := by
  have h := polling_tail_event profile n value values rf co sc 1
  have heq : 10+n+1 = 11+n := by omega
  rw [heq] at h
  exact h

theorem polling_store_event :
    (pg).event? (12+n) = some (polledStoreEvent (7+2*n) value) := by
  have h := polling_tail_event profile n value values rf co sc 2
  have heq : 10+n+2 = 12+n := by omega
  rw [heq] at h
  exact h

theorem polling_data_issue :
    (pg).asyncIssue? 4 = some (⟨thread,3,0,0⟩,dataIssue) := by
  unfold ExecutionGraph.asyncIssue?
  rw [polling_common_prefix profile n value values rf co sc 4 (by decide)]
  rfl

theorem polling_implicit_complete_event :
    (pg).event? 9 = some implicitCompleteEvent := by
  rw [polling_common_prefix profile n value values rf co sc 9 (by decide)]
  rfl

theorem polling_own_complete_tx : (pg).bulkCompleteTxOf 4 9 := by
  have hi := polling_data_issue profile n value values rf co sc
  have hc := polling_implicit_complete_event profile n value values rf co sc
  refine ⟨⟨thread,3,0,0⟩,dataIssue,barrierAddress,16,completion,hi,rfl,
    ⟨⟨thread,3,0,0⟩,dataIssue,implicitCompleteEvent,hi,hc,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
  simp [ExecutionGraph.mbarrier?,hc,implicitCompleteEvent]

theorem polling_completion_in_scope : (pg).strong 9 (10+n) := by
  refine ⟨implicitCompleteEvent,controlEvent (4+2*n) .acquire (waitRecord true),
    polling_implicit_complete_event profile n value values rf co sc,
    polling_success_event profile n value values rf co sc,?_⟩
  exact ⟨Or.inr (Or.inr ⟨.cluster,.cta,rfl,rfl,rfl,rfl⟩),rfl⟩

theorem polling_wait_before_load : (pg).po (10+n) (11+n) := by
  refine ⟨⟨thread,4+2*n,0,0⟩,⟨thread,6+2*n,0,0⟩,?_,?_,rfl,Or.inl (by change 4+2*n < 6+2*n; omega)⟩
  · simp [ExecutionGraph.programPoint,polling_success_event profile n value values rf co sc,controlEvent,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,polling_load_event profile n value values rf co sc,polledLoadEvent,Event.programPoint,EventOrigin.programPoint]

theorem polling_wait_observes_delayed :
    (pg).observesBulkCompletion (delayedMatching n) 4 (10+n) := by
  refine ⟨9,barrierObject,n+2,n+3,completion,waiting,success,
    ⟨.v0,0,0,1,0,16,false,0⟩,polling_own_complete_tx profile n value values rf co sc,
    ?_,?_,by omega,?_,?_,rfl,rfl,?_,?_,Or.inl ⟨rfl,rfl⟩⟩
  · simp [ExecutionGraph.mbarrierPosition,delayedMatching,List.getElem?_append_right,
      List.getElem?_append_left,List.getElem?_map,List.getElem?_range]
  · simp [ExecutionGraph.mbarrierPosition,delayedMatching,List.getElem?_append_right,
      List.getElem?_append_left,List.getElem?_map,List.getElem?_range]
  · simp [ExecutionGraph.mbarrier?,polling_implicit_complete_event profile n value values rf co sc,implicitCompleteEvent]
  · simp [ExecutionGraph.mbarrier?,polling_success_event profile n value values rf co sc,
      controlEvent,waiting,success,waitRecord]
  · simp [delayedMatching,delayed_before_complete_state,lifeAt]
  · simp [delayedMatching,delayed_before_complete_state,delayed_after_complete_state,lifeAt]

end PollingCompletionFacts

#print axioms polling_own_complete_tx
#print axioms polling_wait_observes_delayed

theorem delayed_history_positions (n : Nat) (object : PhysicalByte) (index id : Nat)
    (h : ExecutionGraph.mbarrierPosition (delayedMatching n) object index id) :
    object = barrierObject ∧
      ((index = 0 ∧ id = 2) ∨ (index = 1 ∧ id = 3) ∨
       (∃ i, i< n ∧ index=2+i ∧ id=10+i) ∨
       (index=n+2 ∧ id=9) ∨ (index=n+3 ∧ id=10+n)) := by
  by_cases ho : object = barrierObject
  · refine ⟨ho,?_⟩
    subst object
    change (([2,3]++(List.range n).map (10+·))++[9,10+n])[index]? = some id at h
    by_cases hi : index < 2
    · have hindex : index=0 ∨ index=1 := by omega
      rcases hindex with rfl | rfl
      · simp at h
        exact Or.inl ⟨rfl,h.symm⟩
      · simp at h
        exact Or.inr (Or.inl ⟨rfl,h.symm⟩)
    · have h2 : 2 ≤ index := by omega
      rw [List.append_assoc,List.getElem?_append_right (by exact h2)] at h
      change (((List.range n).map (10+·))++[9,10+n])[index-2]? = some id at h
      by_cases hr : index-2< n
      · rw [List.getElem?_append_left (by simpa using hr)] at h
        simp [List.getElem?_map,List.getElem?_range,hr] at h
        exact Or.inr (Or.inr (Or.inl ⟨index-2,hr,by omega,h.symm⟩))
      · rw [List.getElem?_append_right (by simpa using (show n  ≤  index - 2 by omega))] at h
        simp only [List.length_map,List.length_range] at h
        have he : index-2-n=0 ∨ index-2-n=1 ∨ 2  ≤  index - 2 - n := by omega
        rcases he with he | he | he
        · rw [he] at h
          have hid : id=9 := Option.some.inj h.symm
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,hid⟩)))
        · rw [he] at h
          have hid : id=10+n := Option.some.inj h.symm
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,hid⟩)))
        · have hn : ([9,10+n] : List Nat)[index-2-n]? = none :=
            List.getElem?_eq_none (by simpa using he)
          rw [hn] at h
          cases h
  · simp [ExecutionGraph.mbarrierPosition,delayedMatching,ho] at h

theorem delayed_history_nodup (n : Nat) (object : PhysicalByte) :
    ((delayedMatching n).history object).Nodup := by
  by_cases ho : object = barrierObject
  · simp only [delayedMatching,ho,↓reduceIte]
    rw [List.nodup_append]
    constructor
    · rw [List.nodup_append]
      refine ⟨by decide,?_,?_⟩
      · apply (List.nodup_range (n := n)).map
        intro i j hij
        change 10+i = 10+j at hij
        omega
      · intro a ha b hb heq
        simp at ha
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
        have hi := List.mem_range.mp hi
        rcases ha with rfl | rfl <;> omega
    · constructor
      · simp
        omega
      · intro a ha b hb heq
        rcases List.mem_append.mp ha with ha | ha
        · simp at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
          have hi := List.mem_range.mp hi
          simp at hb
          rcases hb with rfl | rfl <;> omega
  · simp [delayedMatching,ho]

theorem delayed_failure_state (n i : Nat) (hi : i< n) :
    delayedLife n (2+i) = lifeAt 2 ∧ delayedLife n (2+i+1) = lifeAt 2 := by
  have h0 : 2+i≠0 := by omega
  have h1 : 2+i≠1 := by omega
  have hle : 2+i ≤ n+2 := by omega
  have h0' : 2+i+1≠0 := by omega
  have h1' : 2+i+1≠1 := by omega
  have hle' : 2+i+1 ≤ n+2 := by omega
  simp [delayedLife,h0,h1,hle,h0',h1',hle']

theorem delayed_failure_transition (n i : Nat) (hi : i< n) :
    (delayedLife n (2+i)).apply 0 (waitRecord false) = .ok (delayedLife n (2+i+1)) := by
  rw [(delayed_failure_state n i hi).1,(delayed_failure_state n i hi).2]
  exact failed_wait_keeps_pending_phase

theorem delayed_completion_transition (n : Nat) :
    (delayedLife n (n+2)).apply 0 completion.operation = .ok (delayedLife n (n+3)) := by
  rw [delayed_before_complete_state,delayed_after_complete_state]
  exact implicit_complete_transition

theorem delayed_success_transition (n : Nat) :
    (delayedLife n (n+3)).apply 0 waiting.operation = .ok (delayedLife n (n+4)) := by
  have hnext : delayedLife n (n+4) = lifeAt 3 := by
    simp [delayedLife]
  rw [delayed_after_complete_state,hnext]
  exact acquire_wait_transition

#print axioms delayed_history_positions
#print axioms delayed_failure_transition
#print axioms delayed_completion_transition

def failedWaitRecord : MBarrierRecord := ⟨barrierAddress,.acquire,.cta,waitRecord false⟩

section PollingControlInventory
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "pg" => pollingGraph profile n value values rf co sc

theorem polling_small_mbarrier_cases (id : Nat) (record : MBarrierRecord)
    (hi : id<10) (hm : (pg).mbarrier? id = some record) :
    (id=2 ∧ record=initRecord) ∨ (id=3 ∧ record=arrival) ∨ (id=9 ∧ record=completion) := by
  have hg := polling_common_prefix profile n value values rf co sc id hi
  unfold ExecutionGraph.mbarrier? at hm
  rw [hg] at hm
  have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [commonTmaPrefix,afterTma,afterArrive,afterInit,state,MachineState.initial,
      MachineState.advance,tma2DEvents,zeroData,descriptorEvent,controlEvent,initRecord,
      arrival,completion,tile,TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,
      TensorElementType.bytes]

theorem polling_failed_mbarrier (i : Nat) (hi : i< n) :
    (pg).mbarrier? (10+i) = some failedWaitRecord := by
  simp [ExecutionGraph.mbarrier?,polling_failed_event profile n value values rf co sc i hi,
    failedWait,controlEvent,failedWaitRecord]

theorem polling_true_mbarrier :
    (pg).mbarrier? (10+n) = some waiting := by
  simp [ExecutionGraph.mbarrier?,polling_success_event profile n value values rf co sc,
    controlEvent,waiting,success,waitRecord]

theorem polling_later_no_mbarrier (i : Nat) (hi : 0< i) :
    (pg).mbarrier? (10+n+i) = none := by
  unfold ExecutionGraph.mbarrier?
  rw [polling_tail_event]
  by_cases hsmall : i<5
  · have hc : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp [polledLoadEvent,polledStoreEvent]
  · rw [List.getElem?_append_right (by simpa using (show 5 ≤ i by omega))]
    cases he : (observationSites.map
      (fun site => observerEvent geometry.launch site (values site.physical)))[i-5]? with
    | none => rfl
    | some event =>
      have hm := List.mem_of_getElem? he
      obtain ⟨site,_,rfl⟩ := List.mem_map.mp hm
      rfl

theorem polling_all_mbarrier_cases (id : Nat) (record : MBarrierRecord)
    (hm : (pg).mbarrier? id = some record) :
    (id=2 ∧ record=initRecord) ∨ (id=3 ∧ record=arrival) ∨ (id=9 ∧ record=completion) ∨
      (∃ i, i< n ∧ id=10+i ∧ record=failedWaitRecord) ∨ (id=10+n ∧ record=waiting) := by
  by_cases hi : id<10
  · rcases polling_small_mbarrier_cases profile n value values rf co sc id record hi hm with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · by_cases hmid : id<10+n
    · have heq : id=10+(id-10) := by omega
      have hr : record=failedWaitRecord := by
        have he := polling_failed_mbarrier profile n value values rf co sc (id-10) (by omega)
        rw [←heq] at he
        exact Option.some.inj (hm.symm.trans he)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨id-10,by omega,heq,hr⟩)))
    · by_cases heq : id=10+n
      · rw [heq,polling_true_mbarrier] at hm
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨heq,Option.some.inj hm.symm⟩)))
      · have hdelta : 0< id-(10+n) := by omega
        have he := polling_later_no_mbarrier profile n value values rf co sc (id-(10+n)) hdelta
        have hindex : 10+n+(id-(10+n))=id := by omega
        rw [hindex,hm] at he
        cases he

end PollingControlInventory

#print axioms polling_all_mbarrier_cases

theorem delayed_init_position (n : Nat) :
    ExecutionGraph.mbarrierPosition (delayedMatching n) barrierObject 0 2 := by
  simp [ExecutionGraph.mbarrierPosition,delayedMatching]
theorem delayed_arrival_position (n : Nat) :
    ExecutionGraph.mbarrierPosition (delayedMatching n) barrierObject 1 3 := by
  simp [ExecutionGraph.mbarrierPosition,delayedMatching]
theorem delayed_failed_position (n i : Nat) (hi : i< n) :
    ExecutionGraph.mbarrierPosition (delayedMatching n) barrierObject (2+i) (10+i) := by
  have heq : 2+i = i+1+1 := by omega
  rw [heq]
  simp [ExecutionGraph.mbarrierPosition,delayedMatching,List.getElem?_append,
    List.getElem?_map,List.getElem?_range,hi]
theorem delayed_complete_position (n : Nat) :
    ExecutionGraph.mbarrierPosition (delayedMatching n) barrierObject (n+2) 9 := by
  simp [ExecutionGraph.mbarrierPosition,delayedMatching,List.getElem?_append,
    List.getElem?_map,List.getElem?_range]
theorem delayed_true_position (n : Nat) :
    ExecutionGraph.mbarrierPosition (delayedMatching n) barrierObject (n+3) (10+n) := by
  simp [ExecutionGraph.mbarrierPosition,delayedMatching,List.getElem?_append,
    List.getElem?_map,List.getElem?_range]

section DelayedObjectProtocol
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "pg" => pollingGraph profile n value values rf co sc

theorem polling_init_mbarrier : (pg).mbarrier? 2 = some initRecord := by
  unfold ExecutionGraph.mbarrier?
  rw [polling_common_prefix profile n value values rf co sc 2 (by decide)]
  rfl
theorem polling_arrival_mbarrier : (pg).mbarrier? 3 = some arrival := by
  unfold ExecutionGraph.mbarrier?
  rw [polling_common_prefix profile n value values rf co sc 3 (by decide)]
  rfl
theorem polling_complete_mbarrier : (pg).mbarrier? 9 = some completion := by
  simp [ExecutionGraph.mbarrier?,polling_implicit_complete_event profile n value values rf co sc,
    implicitCompleteEvent]

theorem delayed_protocol_covers (id : Nat) (record : MBarrierRecord)
    (hm : (pg).mbarrier? id = some record) :
    ∃ object index, (pg).layout record.address = some object ∧
      ExecutionGraph.mbarrierPosition (delayedMatching n) object index id := by
  rcases polling_all_mbarrier_cases profile n value values rf co sc id record hm with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨barrierObject,0,rfl,delayed_init_position n⟩
  · exact ⟨barrierObject,1,rfl,delayed_arrival_position n⟩
  · exact ⟨barrierObject,n+2,rfl,delayed_complete_position n⟩
  · exact ⟨barrierObject,2+i,rfl,delayed_failed_position n i hi⟩
  · exact ⟨barrierObject,n+3,rfl,delayed_true_position n⟩

theorem delayed_protocol_entries (object : PhysicalByte) (index id : Nat)
    (hp : ExecutionGraph.mbarrierPosition (delayedMatching n) object index id) :
    ∃ record, (pg).mbarrier? id = some record ∧
      (pg).layout record.address = some object ∧ record.qualifiersValid := by
  obtain ⟨rfl,h⟩ := delayed_history_positions n object index id hp
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨initRecord,polling_init_mbarrier profile n value values rf co sc,rfl,by decide⟩
  · exact ⟨arrival,polling_arrival_mbarrier profile n value values rf co sc,rfl,by decide⟩
  · exact ⟨failedWaitRecord,polling_failed_mbarrier profile n value values rf co sc i hi,rfl,by decide⟩
  · exact ⟨completion,polling_complete_mbarrier profile n value values rf co sc,rfl,by decide⟩
  · exact ⟨waiting,polling_true_mbarrier profile n value values rf co sc,rfl,by decide⟩

theorem delayed_protocol_transition (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (hp : ExecutionGraph.mbarrierPosition (delayedMatching n) object index id)
    (hr : (pg).mbarrier? id = some record) :
    ((delayedMatching n).state object index).apply ((delayedMatching n).selectedPhase id) record.operation =
      .ok ((delayedMatching n).state object (index+1)) := by
  obtain ⟨rfl,h⟩ := delayed_history_positions n object index id hp
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [polling_init_mbarrier] at hr
    have heq := Option.some.inj hr.symm
    subst record
    simp [delayedMatching,delayedLife,initialize_transition]
  · rw [polling_arrival_mbarrier] at hr
    have heq := Option.some.inj hr.symm
    subst record
    simp [delayedMatching,delayedLife,arrive_transition]
  · rw [polling_failed_mbarrier profile n value values rf co sc i hi] at hr
    have heq := Option.some.inj hr.symm
    subst record
    simpa [delayedMatching,failedWaitRecord] using delayed_failure_transition n i hi
  · rw [polling_complete_mbarrier] at hr
    have heq := Option.some.inj hr.symm
    subst record
    have heq : n+2+1=n+3 := by omega
    simpa [delayedMatching,heq] using delayed_completion_transition n
  · rw [polling_true_mbarrier] at hr
    have heq := Option.some.inj hr.symm
    subst record
    have heq : n+3+1=n+4 := by omega
    simpa [delayedMatching,heq] using delayed_success_transition n

end DelayedObjectProtocol

#print axioms delayed_protocol_transition

def historyInstruction (n index : Nat) : Nat :=
  if index<2 then index+1 else if index< n+2 then 2*index else 2*index-2

theorem history_instruction_monotone (n i j : Nat) (hij : i ≤ j) :
    historyInstruction n i ≤ historyInstruction n j := by
  by_cases hi : i<2 <;> by_cases hj : j<2 <;>
    by_cases hin : i< n+2 <;> by_cases hjn : j< n+2 <;>
    simp [historyInstruction,hi,hj,hin,hjn] <;> omega

section DelayedOrderFacts
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "pg" => pollingGraph profile n value values rf co sc

theorem delayed_program_point (object : PhysicalByte) (index id : Nat) (point : ProgramPoint)
    (hp : ExecutionGraph.mbarrierPosition (delayedMatching n) object index id)
    (hpoint : (pg).programPoint id = some point) :
    point.phase=0 ∧ point.instruction=historyInstruction n index := by
  obtain ⟨rfl,h⟩ := delayed_history_positions n object index id hp
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · unfold ExecutionGraph.programPoint at hpoint
    rw [polling_common_prefix profile n value values rf co sc 2 (by decide)] at hpoint
    have he : point=⟨thread,1,0,0⟩ := Option.some.inj hpoint.symm
    subst point
    simp [historyInstruction]
  · unfold ExecutionGraph.programPoint at hpoint
    rw [polling_common_prefix profile n value values rf co sc 3 (by decide)] at hpoint
    have he : point=⟨thread,2,0,0⟩ := Option.some.inj hpoint.symm
    subst point
    simp [historyInstruction]
  · have he : (pg).programPoint (10+i) = some ⟨thread,4+2*i,0,0⟩ := by
      simp [ExecutionGraph.programPoint,polling_failed_event profile n value values rf co sc i hi,
        failedWait,controlEvent,Event.programPoint,EventOrigin.programPoint]
    rw [he] at hpoint
    have he := Option.some.inj hpoint.symm
    subst point
    constructor
    · rfl
    · have hlo : ¬2+i<2 := by omega
      have hhi : 2+i< n+2 := by omega
      simp [historyInstruction,hlo,hhi]
      omega
  · have he : (pg).programPoint 9 = none := by
      simp [ExecutionGraph.programPoint,polling_implicit_complete_event profile n value values rf co sc,
        implicitCompleteEvent,Event.programPoint,EventOrigin.programPoint]
    rw [he] at hpoint
    cases hpoint
  · have he : (pg).programPoint (10+n) = some ⟨thread,4+2*n,0,0⟩ := by
      simp [ExecutionGraph.programPoint,polling_success_event profile n value values rf co sc,
        controlEvent,Event.programPoint,EventOrigin.programPoint]
    rw [he] at hpoint
    have he := Option.some.inj hpoint.symm
    subst point
    constructor
    · rfl
    · have hlo : ¬n+3<2 := by omega
      have hhi : ¬n+3< n+2 := by omega
      simp [historyInstruction,hlo,hhi]
      omega

theorem delayed_program_order (object : PhysicalByte) (i j a b : Nat)
    (ha : ExecutionGraph.mbarrierPosition (delayedMatching n) object i a)
    (hb : ExecutionGraph.mbarrierPosition (delayedMatching n) object j b)
    (hpo : (pg).po a b) : i< j := by
  obtain ⟨pa,pb,hpa,hpb,_,hp⟩ := hpo
  have hai := delayed_program_point profile n value values rf co sc object i a pa ha hpa
  have hbj := delayed_program_point profile n value values rf co sc object j b pb hb hpb
  rcases hp with hp | ⟨heq,hphase⟩
  · rw [hai.2,hbj.2] at hp
    by_contra hn
    have hm := history_instruction_monotone n j i (by omega)
    omega
  · rw [hai.1,hbj.1] at hphase
    omega

end DelayedOrderFacts

#print axioms delayed_program_order

theorem delayed_arrival_history (n : Nat) (object : PhysicalByte) (index : Nat)
    (hp : ExecutionGraph.mbarrierPosition (delayedMatching n) object index 3) :
    object=barrierObject ∧ index=1 := by
  obtain ⟨ho,h⟩ := delayed_history_positions n object index 3 hp
  refine ⟨ho,?_⟩
  rcases h with ⟨he,hi⟩ | ⟨he,hi⟩ | ⟨i,_,he,hi⟩ | ⟨he,hi⟩ | ⟨he,hi⟩ <;> omega

section DelayedProtocolAssembly
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "pg" => pollingGraph profile n value values rf co sc

theorem polling_delayed_mbarrier_protocol : (pg).MBarrierProtocol (delayedMatching n) := by
  constructor
  · exact delayed_history_nodup n
  · exact delayed_protocol_covers profile n value values rf co sc
  · exact delayed_protocol_entries profile n value values rf co sc
  · intro object
    by_cases ho : object=barrierObject <;>
      simp [delayedMatching,ho,delayedLife,lifeAt]
  · exact delayed_protocol_transition profile n value values rf co sc
  · exact delayed_program_order profile n value values rf co sc
  · intro object index id record wait token hp hr hop ht
    rcases polling_all_mbarrier_cases profile n value values rf co sc id record hr with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp_all [initRecord,arrival,completion,failedWaitRecord,waiting,success,waitRecord]
    all_goals cases hop; cases ht
  · intro object index id record count drop tx noComplete token active hp hr hop ha hgt
    rcases polling_all_mbarrier_cases profile n value values rf co sc id record hr with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases hop
    · obtain ⟨rfl,rfl⟩ := delayed_arrival_history n object index hp
      have he : active=⟨.v0,0,0,1,1,0,false,0⟩ := by
        simpa [delayedMatching,delayedLife,lifeAt] using ha.symm
      subst active
      change 0<0 at hgt
      omega
    · cases hop
    · cases hop
    · cases hop

end DelayedProtocolAssembly

#print axioms polling_delayed_mbarrier_protocol

section PolledDataVisibility
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "pg" => pollingGraph profile n value values rf co sc

theorem polling_zero0_acquired :
    (pg).bulkAcquiringCompletion (delayedMatching n) 7 (10+n) := by
  have hi := polling_data_issue profile n value values rf co sc
  have he : (pg).event? 7 = some ((zeroData 3)[0]'(by decide)) := by
    rw [polling_common_prefix profile n value values rf co sc 7 (by decide)]
    rfl
  refine ⟨4,waiting,
    ⟨⟨thread,3,0,0⟩,dataIssue,(zeroData 3)[0]'(by decide),hi,he,rfl⟩,?_,
    polling_wait_observes_delayed profile n value values rf co sc,
    ⟨9,polling_own_complete_tx profile n value values rf co sc,
      polling_completion_in_scope profile n value values rf co sc⟩,
    polling_true_mbarrier profile n value values rf co sc,rfl⟩
  simp [ExecutionGraph.memory?,he,zeroData,Event.memory?]

theorem polling_zero0_to_load (barriers : BarrierMatching) (i : Fin 8) :
    (pg).wgmmaAwareCause barriers (delayedMatching n) ⟨1,i.val⟩ 7 (11+n) := by
  let address := zero0.footprint.byteAt i
  have hwrite : (pg).memory? 7 =
      some ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero0⟩ := by
    unfold ExecutionGraph.memory?
    rw [polling_common_prefix profile n value values rf co sc 7 (by decide)]
    rfl
  have hread : (pg).memory? (11+n) =
      some ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (readAccess value),none⟩ := by
    simp [ExecutionGraph.memory?,polling_load_event profile n value values rf co sc,
      polledLoadEvent,Event.memory?]
  have hlayout := shared_zero_byte_resolves i
  have hx : (pg).accessesAddress 7 address ⟨1,i.val⟩ :=
    ⟨hlayout,_,zero0,hwrite,Or.inr rfl,zero0.footprint.at_mem i⟩
  have hy : (pg).accessesAddress (11+n) address ⟨1,i.val⟩ :=
    ⟨hlayout,_,readAccess value,hread,Or.inl rfl,zero0.footprint.at_mem i⟩
  have hb : (pg).bulkCompletionCause (delayedMatching n)
      ((pg).wgmmaAwareBaseCausality barriers (delayedMatching n)) ⟨1,i.val⟩ 7 (11+n) :=
    ⟨10+n,address,address,polling_zero0_acquired profile n value values rf co sc,hx,hy,
      ⟨_,hwrite,rfl⟩,Or.inl ⟨_,hread,rfl⟩,
      Or.inl ⟨rfl,(pg).po_into_wgmma_base barriers (delayedMatching n)
        (polling_wait_before_load profile n value values rf co sc)⟩⟩
  exact Or.inl (Or.inr (Or.inl hb))

theorem polling_failed_wait_cannot_observe (m : MBarrierMatching) (issue i : Nat) (hi : i< n) :
    ¬ (pg).observesBulkCompletion m issue (10+i) := by
  intro h
  obtain ⟨record,wait,hr,hop,hs⟩ := (pg).bulk_completion_wait_is_true m issue (10+i) h
  rw [polling_failed_mbarrier profile n value values rf co sc i hi] at hr
  have heq := Option.some.inj hr.symm
  subst record
  have heq : wait = ⟨.primary,.parity 0,false,none⟩ :=
    MBarrierOperation.wait.inj hop.symm
  subst wait
  cases hs

theorem polling_failed_wait_cannot_acquire (m : MBarrierMatching) (effect i : Nat) (hi : i< n) :
    ¬ (pg).bulkAcquiringCompletion m effect (10+i) := by
  rintro ⟨issue,_,_,_,h,_⟩
  exact polling_failed_wait_cannot_observe profile n value values rf co sc m issue i hi h

end PolledDataVisibility

#print axioms polling_zero0_to_load
#print axioms polling_failed_wait_cannot_acquire

end PTX.Tests.TmaConsumer

namespace PTX.Tests.TmaConsumer
open PTX.Model PTX.Tests.TmaDataExecution

def pollingTail (n : Nat) (value : BitVec 64) : List (Event SymbolicByte) :=
  [controlEvent (4+2*n) .acquire (waitRecord true),
   polledLoadEvent (6+2*n) value,polledStoreEvent (7+2*n) value,
   ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩,
   ⟨.boundary geometry.launch,.boundary .kernelEnd⟩]

section PolledMemoryInventory
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "pg" => pollingGraph profile n value values rf co sc

theorem polling_event_partition (id : Nat) (event : Event SymbolicByte)
    (he : (pg).event? id = some event) :
    (id<10 ∧ commonTmaPrefix[id]? = some event) ∨
    (∃ i, i< n ∧ id=10+i ∧ event=failedWait i) ∨
    (∃ i, i<5 ∧ id=10+n+i ∧ (pollingTail n value)[i]? = some event) ∨
    (15+n ≤ id ∧ ∃ site ∈ observationSites,
      event=observerEvent geometry.launch site (values site.physical)) := by
  by_cases hfirst : id<10
  · exact Or.inl ⟨hfirst,by rwa [polling_common_prefix profile n value values rf co sc id hfirst] at he⟩
  · by_cases hmid : id<10+n
    · have heq : id=10+(id-10) := by omega
      have hf := polling_failed_event profile n value values rf co sc (id-10) (by omega)
      rw [←heq,he] at hf
      exact Or.inr (Or.inl ⟨id-10,by omega,heq,Option.some.inj hf⟩)
    · have hi : 10+n ≤ id := by omega
      have heq : id=10+n+(id-(10+n)) := by omega
      have ht := polling_tail_event profile n value values rf co sc (id-(10+n))
      rw [←heq,he] at ht
      change some event = (pollingTail n value++observationSites.map
        (fun site => observerEvent geometry.launch site (values site.physical)))[id-(10+n)]? at ht
      by_cases htail : id-(10+n)<5
      · have hp : (pollingTail n value)[id-(10+n)]? = some event := by
          rw [List.getElem?_append_left (by exact htail)] at ht
          exact ht.symm
        exact Or.inr (Or.inr (Or.inl ⟨id-(10+n),htail,heq,hp⟩))
      · rw [List.getElem?_append_right (by change 5 ≤ id-(10+n); omega)] at ht
        obtain ⟨site,hs,hevent⟩ := List.mem_map.mp (List.mem_of_getElem? ht.symm)
        exact Or.inr (Or.inr (Or.inr ⟨by omega,site,hs,hevent.symm⟩))

theorem polling_write_cases (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (pg).toByteGraph.writes id byte written) :
    (id=7 ∧ zero0.atPhysical memory.layout byte written) ∨
    (id=8 ∧ zero8.atPhysical memory.layout byte written) ∨
    (id=12+n ∧ (outputAccess value).atPhysical memory.layout byte written) := by
  obtain ⟨operation,hm,access,hw,hphysical⟩ := hw
  change (pg).memory? id = some operation at hm
  change access.atPhysical memory.layout byte written at hphysical
  obtain ⟨event,he,hop⟩ : ∃ event, (pg).event? id = some event ∧ event.memory? = some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases polling_event_partition profile n value values rf co sc id event he with
    ⟨hi,hraw⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨i,hi,rfl,hraw⟩ | ⟨_,site,_,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [commonTmaPrefix,afterTma,afterArrive,afterInit,state,MachineState.initial,
        MachineState.advance,tma2DEvents,zeroData,descriptorEvent,controlEvent,
        List.getElem?_append,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals simp only [Event.memory?] at hop
    all_goals cases hop
    all_goals cases hw
    all_goals first | exact Or.inl ⟨rfl,hphysical⟩ | exact Or.inr (Or.inl ⟨rfl,hphysical⟩)
  · cases hop
  · have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp only [pollingTail,List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals cases hraw
    all_goals simp only [polledLoadEvent,polledStoreEvent,controlEvent,Event.memory?] at hop
    all_goals cases hop
    all_goals cases hw
    have heq : 10+n+2=12+n := by omega
    exact Or.inr (Or.inr ⟨heq,hphysical⟩)
  · cases hop
    cases hw

theorem polling_read_cases (id : Nat) (byte : PhysicalByte) (readValue : SymbolicByte)
    (hr : (pg).toByteGraph.reads id byte readValue) :
    (id=6 ∧ descriptorAccess.atPhysical memory.layout byte readValue) ∨
    (id=11+n ∧ (readAccess value).atPhysical memory.layout byte readValue) ∨
    (∃ site ∈ observationSites,
      (pg).event? id = some (observerEvent geometry.launch site (values site.physical)) ∧
      (MemoryAccess.mk (singletonFootprint site.address) (fun _ => values site.physical)).atPhysical
        memory.layout byte readValue) := by
  obtain ⟨operation,hm,access,hr,hphysical⟩ := hr
  change (pg).memory? id = some operation at hm
  change access.atPhysical memory.layout byte readValue at hphysical
  obtain ⟨event,he,hop⟩ : ∃ event, (pg).event? id = some event ∧ event.memory? = some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases polling_event_partition profile n value values rf co sc id event he with
    ⟨hi,hraw⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨i,hi,rfl,hraw⟩ | ⟨_,site,hs,rfl⟩
  · have hc : id=0 ∨ id=1 ∨ id=2 ∨ id=3 ∨ id=4 ∨ id=5 ∨ id=6 ∨ id=7 ∨ id=8 ∨ id=9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [commonTmaPrefix,afterTma,afterArrive,afterInit,state,MachineState.initial,
        MachineState.advance,tma2DEvents,zeroData,descriptorEvent,controlEvent,
        List.getElem?_append,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals norm_num at hraw
    all_goals cases hraw
    all_goals simp only [Event.memory?] at hop
    all_goals cases hop
    all_goals cases hr
    exact Or.inl ⟨rfl,hphysical⟩
  · cases hop
  · have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp only [pollingTail,List.getElem?_cons_zero,List.getElem?_cons_succ] at hraw
    all_goals cases hraw
    all_goals simp only [polledLoadEvent,polledStoreEvent,controlEvent,Event.memory?] at hop
    all_goals cases hop
    all_goals cases hr
    have heq : 10+n+1=11+n := by omega
    exact Or.inr (Or.inl ⟨heq,hphysical⟩)
  · cases hop
    cases hr
    exact Or.inr (Or.inr ⟨site,hs,he,hphysical⟩)

end PolledMemoryInventory
#print axioms polling_read_cases
#print axioms polling_write_cases


namespace PollingValues
open PTX.Model PTX.Tests.TmaDataExecution PTX.Tests.TmaConsumer

section Values
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => pollingGraph profile n value values rf co sc

theorem actual_write_cases (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes id byte written) :
    (id=7 ∧ zero0.atPhysical memory.layout byte written) ∨
    (id=8 ∧ zero8.atPhysical memory.layout byte written) ∨
    (id=12+n ∧ (outputAccess value).atPhysical memory.layout byte written) :=
  polling_write_cases profile n value values rf co sc id byte written hw

theorem actual_read_cases (id : Nat) (byte : PhysicalByte) (readValue : SymbolicByte)
    (hr : (g).toByteGraph.reads id byte readValue) :
    (id=6 ∧ descriptorAccess.atPhysical memory.layout byte readValue) ∨
    (id=11+n ∧ (readAccess value).atPhysical memory.layout byte readValue) ∨
    (∃ site ∈ observationSites,
      (g).event? id = some (observerEvent geometry.launch site (values site.physical)) ∧
      (MemoryAccess.mk (singletonFootprint site.address) (fun _ => values site.physical)).atPhysical
        memory.layout byte readValue) :=
  polling_read_cases profile n value values rf co sc id byte readValue hr

theorem actual_zero0_to_load (barriers : BarrierMatching) (i : Fin 8) :
    (g).wgmmaAwareCause barriers (delayedMatching n) ⟨1,i.val⟩ 7 (11+n) :=
  polling_zero0_to_load profile n value values rf co sc barriers i

theorem polling_exit_event :
    (g).event? (13+n) = some ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩ := by
  have h := polling_tail_event profile n value values rf co sc 3
  have heq : 10+n+3=13+n := by omega
  rw [heq] at h
  exact h

theorem polling_end_event :
    (g).event? (14+n) = some ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ := by
  have h := polling_tail_event profile n value values rf co sc 4
  have heq : 10+n+4=14+n := by omega
  rw [heq] at h
  exact h

theorem shared0_writer_unique (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation = 1 ∧ byte.offset < 8)
    (hw : (g).toByteGraph.writes id byte written) : id = 7 ∧ written = .bits 0 := by
  rcases actual_write_cases profile n value values rf co sc id byte written hw with
    ⟨hid,hzero⟩ | ⟨hid,hzero⟩ | ⟨hid,hout⟩
  · exact ⟨hid,zero_write_payload zero0 (Or.inl rfl) byte written hzero⟩
  · have hbounds := zero_physical_bounds zero8 (Or.inr rfl) byte written hzero
    norm_num [zero8] at hbounds
    omega
  · have hbounds := output_physical_bounds value byte written hout
    omega

theorem actual_no_load_write (byte : PhysicalByte) (written : SymbolicByte) :
    ¬ (g).toByteGraph.writes (11+n) byte written := by
  intro hw
  rcases actual_write_cases profile n value values rf co sc (11+n) byte written hw with
    ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega

theorem actual_load_zero_write_no_race (barriers : BarrierMatching) :
    ¬ (g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers (delayedMatching n)) (11+n) 7 := by
  rintro ⟨byte,hconflict,hforward,hbackward,hstrong⟩
  rcases hconflict with ⟨_,_,(⟨⟨written,hw⟩,_⟩ | ⟨_,⟨written,hw⟩⟩)⟩
  · exact actual_no_load_write profile n value values rf co sc byte written hw
  · have hz : zero0.atPhysical memory.layout byte written := by
      rcases actual_write_cases profile n value values rf co sc 7 byte written hw with
        ⟨_,hz⟩ | ⟨h,_⟩ | ⟨h,_⟩
      · exact hz
      · omega
      · omega
    have hb := zero_physical_bounds zero0 (Or.inl rfl) byte written hz
    rcases byte with ⟨allocation,offset⟩
    have ha : allocation = 1 := hb.1
    have hi : offset < 8 := hb.2.2
    subst allocation
    exact hbackward (actual_zero0_to_load profile n value values rf co sc barriers ⟨offset,hi⟩)

theorem actual_load_untainted (barriers : BarrierMatching) (i : Fin 8) :
    ¬ (g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers (delayedMatching n)) (11+n) ⟨1,i.val⟩ := by
  rintro (⟨write,written,hw,hrace,_⟩ | ⟨first,last,a,b,ha,hb,hrace,_⟩)
  · obtain ⟨hwrite,_⟩ := shared0_writer_unique profile n value values rf co sc write ⟨1,i.val⟩ written
      ⟨rfl,i.isLt⟩ hw
    subst write
    exact actual_load_zero_write_no_race profile n value values rf co sc barriers hrace
  · obtain ⟨hfirst,_⟩ := shared0_writer_unique profile n value values rf co sc first ⟨1,i.val⟩ a
      ⟨rfl,i.isLt⟩ ha
    obtain ⟨hlast,_⟩ := shared0_writer_unique profile n value values rf co sc last ⟨1,i.val⟩ b
      ⟨rfl,i.isLt⟩ hb
    subst first; subst last
    obtain ⟨byte,hconflict,_⟩ := hrace
    exact hconflict.1 rfl

theorem actual_zero_write_byte (i : Fin 8) :
    (g).toByteGraph.writes 7 ⟨1,i.val⟩ (.bits 0) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero0⟩,?_,
    zero0,rfl,zero0.footprint.byteAt i,MemoryAccess.atAddress_byteAt zero0 i,shared_zero_byte_resolves i⟩
  change ((g).event? 7).bind Event.memory? = _
  rw [polling_common_prefix profile n value values rf co sc 7 (by decide)]
  rfl

theorem actual_load_read_byte (i : Fin 8) :
    (g).toByteGraph.reads (11+n) ⟨1,i.val⟩ (integerBytes 8 value i) := by
  refine ⟨⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (readAccess value),none⟩,?_,
    readAccess value,rfl,(readAccess value).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (readAccess value) i,shared_zero_byte_resolves i⟩
  change ((g).event? (11+n)).bind Event.memory? = _
  rw [polling_load_event profile n value values rf co sc]
  rfl

theorem polled_load_value_from_enabled_laws (barriers : BarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers (delayedMatching n))) :
    value = 0 := by
  apply integerBytes_injective 8 value 0
  intro i
  have hread := actual_load_read_byte profile n value values rf co sc i
  have hwrite := actual_zero_write_byte profile n value values rf co sc i
  have hz : integerBytes 8 value i = .bits 0 :=
    ByteGraph.observer_value_of_latest _ (g).po ((g).wgmmaAwareCause barriers (delayedMatching n))
      laws.sources laws.values laws.writeBeforeRead (11+n) 7 ⟨1,i.val⟩
      (integerBytes 8 value i) (.bits 0) hread
      (actual_load_untainted profile n value values rf co sc barriers i) hwrite
      (fun written hw => (shared0_writer_unique profile n value values rf co sc 7 ⟨1,i.val⟩ written
        ⟨rfl,i.isLt⟩ hw).2)
      (actual_zero0_to_load profile n value values rf co sc barriers i)
      (by
        intro source hs
        cases source with
        | initial => exact Or.inr (laws.coherenceStructure.2.2.2 ⟨1,i.val⟩ 7 (.bits 0) hwrite)
        | event write =>
          obtain ⟨written,hw⟩ := hs
          have heq := (shared0_writer_unique profile n value values rf co sc write ⟨1,i.val⟩ written
            ⟨rfl,i.isLt⟩ hw).1
          subst write
          exact Or.inl rfl)
  rw [hz]
  simp [integerBytes,bitBytes]

theorem output_store_to_observer (barriers : BarrierMatching) (id : Nat)
    (site : GlobalObservationSite) (hs : site ∈ observationSites)
    (he : (g).event? id = some (observerEvent geometry.launch site (values site.physical)))
    (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (outputAccess value).atPhysical memory.layout byte written)
    (hsite : byte = site.physical) :
    (g).wgmmaAwareCause barriers (delayedMatching n) byte (12+n) id := by
  obtain ⟨address,hv,hl⟩ := hw
  have hc : (outputAccess value).footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hstore : (g).memory? (12+n) =
      some ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (outputAccess value)⟩ := by
    unfold ExecutionGraph.memory?
    rw [polling_store_event profile n value values rf co sc]
    rfl
  have hread : (g).memory? id =
      some ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => values site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  have hsiteLayout : memory.layout site.address = some byte := by
    simpa [hsite] using observationDomain.resolved site hs
  have hreadContains : (singletonFootprint site.address).contains site.address := by
    simp [Footprint.contains,singletonFootprint]
  have hstoreAddress : (g).accessesAddress (12+n) address byte :=
    ⟨hl,_,outputAccess value,hstore,Or.inr rfl,hc⟩
  have hreadAddress : (g).accessesAddress id site.address byte :=
    ⟨hsiteLayout,_,⟨singletonFootprint site.address,fun _ => values site.physical⟩,
      hread,Or.inl rfl,hreadContains⟩
  let exitEvent : Event SymbolicByte := ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩
  let endEvent : Event SymbolicByte := ⟨.boundary geometry.launch,.boundary .kernelEnd⟩
  have hx : (g).event? (13+n) = some exitEvent := by
    rw [polling_exit_event profile n value values rf co sc]
  have hf : (g).event? (14+n) = some endEvent := by
    rw [polling_end_event profile n value values rf co sc]
  have hp : (g).po (12+n) (13+n) := by
    refine ⟨⟨thread,7+2*n,0,0⟩,⟨thread,8+2*n,0,0⟩,?_,?_,rfl,Or.inl (by change 7+2*n < 8+2*n; omega)⟩
    · unfold ExecutionGraph.programPoint
      rw [polling_store_event profile n value values rf co sc]
      rfl
    · simp [ExecutionGraph.programPoint,hx,exitEvent,Event.programPoint,EventOrigin.programPoint]
  have hfinish : (g).completionSW (13+n) (14+n) :=
    Or.inl ⟨exitEvent,endEvent,⟨thread,8+2*n,0,0⟩,geometry.launch,hx,hf,rfl,rfl,rfl,rfl,rfl⟩
  have hobserve : (g).completionSW (14+n) id :=
    (g).boundary_observer_completion_sw (14+n) id endEvent _ geometry.launch site.address
      hf rfl rfl he rfl ⟨_,rfl⟩
  have hord := (g).completion_cause_from_exit barriers byte (12+n) (13+n) (14+n) id address site.address
    .generic .generic hstoreAddress hreadAddress ⟨_,hstore,rfl⟩ ⟨_,hread,rfl⟩ (by decide)
    hp hfinish hobserve
  exact (g).copy_aware_cause_subset_wgmma_cause barriers (delayedMatching n) byte
    ((g).ordinary_cause_subset_copy_aware_cause barriers (delayedMatching n) byte hord)

theorem actual_write_location (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes id byte written) :
    (id = 7 ∧ byte.allocation = 1 ∧ byte.offset < 8) ∨
    (id = 8 ∧ byte.allocation = 1 ∧ 8 ≤ byte.offset ∧ byte.offset < 16) ∨
    (id = (12+n) ∧ byte.allocation = 2 ∧ byte.offset < 8) := by
  rcases actual_write_cases profile n value values rf co sc id byte written hw with
    ⟨hid,hz⟩ | ⟨hid,hz⟩ | ⟨hid,ho⟩
  · have hb := zero_physical_bounds zero0 (Or.inl rfl) byte written hz
    exact Or.inl ⟨hid,hb.1,hb.2.2⟩
  · have hb := zero_physical_bounds zero8 (Or.inr rfl) byte written hz
    exact Or.inr (Or.inl ⟨hid,hb.1,hb.2.1,hb.2.2⟩)
  · exact Or.inr (Or.inr ⟨hid,output_physical_bounds value byte written ho⟩)

theorem actual_writes_unique_per_byte (x y : Nat) (byte : PhysicalByte) (a b : SymbolicByte)
    (hx : (g).toByteGraph.writes x byte a) (hy : (g).toByteGraph.writes y byte b) : x = y := by
  have hx := actual_write_location profile n value values rf co sc x byte a hx
  have hy := actual_write_location profile n value values rf co sc y byte b hy
  rcases hx with ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩ <;>
    rcases hy with ⟨_,_,_⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩ <;> omega

theorem actual_write_read_ordered (barriers : BarrierMatching) (write read : Nat)
    (byte : PhysicalByte) (a b : SymbolicByte)
    (hw : (g).toByteGraph.writes write byte a) (hr : (g).toByteGraph.reads read byte b) :
    (g).wgmmaAwareCause barriers (delayedMatching n) byte write read := by
  have hwrite := actual_write_location profile n value values rf co sc write byte a hw
  rcases actual_read_cases profile n value values rf co sc read byte b hr with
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
    exact actual_zero0_to_load profile n value values rf co sc barriers ⟨offset,hi⟩
  · have hbyte := (observer_physical_shape values site hs byte b hobs).1
    have halloc := observer_allocation site hs
    have hid : write = (12+n) := by
      rcases hwrite with ⟨_,ha,_⟩ | ⟨_,ha,_,_⟩ | ⟨hid,_,_⟩
      · have hb := congrArg PhysicalByte.allocation hbyte
        omega
      · have hb := congrArg PhysicalByte.allocation hbyte
        omega
      · exact hid
    subst write
    have hout : (outputAccess value).atPhysical memory.layout byte a := by
      rcases actual_write_cases profile n value values rf co sc (12+n) byte a hw with
        ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,hout⟩
      · omega
      · omega
      · exact hout
    exact output_store_to_observer profile n value values rf co sc barriers read site hs he byte a hout hbyte

theorem actual_no_data_races (barriers : BarrierMatching) (x y : Nat) :
    ¬ (g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers (delayedMatching n)) x y := by
  rintro ⟨byte,⟨hne,_,(⟨⟨a,hx⟩,(⟨b,hy⟩ | ⟨b,hy⟩)⟩ | ⟨⟨a,hx⟩,⟨b,hy⟩⟩)⟩,hxy,hyx,_⟩
  · exact hxy (actual_write_read_ordered profile n value values rf co sc barriers x y byte a b hx hy)
  · exact hne (actual_writes_unique_per_byte profile n value values rf co sc x y byte a b hx hy)
  · exact hyx (actual_write_read_ordered profile n value values rf co sc barriers y x byte b a hy hx)

theorem actual_no_mixed_size_race (barriers : BarrierMatching) :
    (g).toByteGraph.noMixedSizeRace (g).po ((g).wgmmaAwareCause barriers (delayedMatching n)) := by
  intro x y hr
  exact False.elim (actual_no_data_races profile n value values rf co sc barriers x y hr)

theorem polled_load_value_from_memory_axioms (barriers : BarrierMatching)
    (laws : (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers (delayedMatching n))) :
    value = 0 :=
  polled_load_value_from_enabled_laws profile n value values rf co sc barriers
    (laws (actual_no_mixed_size_race profile n value values rf co sc barriers))

theorem actual_output_write_byte (i : Fin 8) :
    (g).toByteGraph.writes (12+n) ⟨2,i.val⟩ (integerBytes 8 value i) := by
  refine ⟨⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (outputAccess value)⟩,?_,
    outputAccess value,rfl,(outputAccess value).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (outputAccess value) i,output_access_byte_resolves value i⟩
  change ((g).event? (12+n)).bind Event.memory? = _
  rw [polling_store_event profile n value values rf co sc]
  rfl

theorem actual_observer_read (site : GlobalObservationSite) (hs : site ∈ observationSites) :
    ∃ id, (g).event? id = some (observerEvent geometry.launch site (values site.physical)) ∧
      (g).toByteGraph.reads id site.physical (values site.physical) := by
  have hm : observerEvent geometry.launch site (values site.physical) ∈
      (pollingObservedExecution profile n value values).events := by
    rw [polling_observed_events]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨site,hs,rfl⟩)
  obtain ⟨id,hid⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨operation,access,hop,hr,hphysical⟩ :=
    (pollingObservedExecution profile n value values).observer_reads_site site hs
  refine ⟨id,hid,operation,?_,access,hr,hphysical⟩
  change ((pollingObservedExecution profile n value values).events[id]?.bind Event.memory?) = some operation
  rw [hid]
  exact hop

theorem actual_untainted (barriers : BarrierMatching) (id : Nat) (byte : PhysicalByte) :
    ¬ (g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers (delayedMatching n)) id byte := by
  rintro (⟨write,v,_,hrace,_⟩ | ⟨first,last,a,b,_,_,hrace,_⟩)
  · exact actual_no_data_races profile n value values rf co sc barriers id write hrace
  · exact actual_no_data_races profile n value values rf co sc barriers first last hrace

theorem output_writer_unique (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation = 2) (hw : (g).toByteGraph.writes id byte written) : id = (12+n) := by
  rcases actual_write_location profile n value values rf co sc id byte written hw with
    ⟨_,ha,_⟩ | ⟨_,ha,_,_⟩ | ⟨hid,_,_⟩
  · omega
  · omega
  · exact hid

theorem output_matches_actual_store (barriers : BarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers (delayedMatching n)))
    (i : Fin 8) : values ⟨2,i.val⟩ = integerBytes 8 value i := by
  have hs : outputSite i ∈ observationSites :=
    List.mem_append_left _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  obtain ⟨id,he,hr⟩ := actual_observer_read profile n value values rf co sc (outputSite i) hs
  have hw := actual_output_write_byte profile n value values rf co sc i
  have hphysical : (outputAccess value).atPhysical memory.layout ⟨2,i.val⟩ (integerBytes 8 value i) :=
    ⟨(outputAccess value).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (outputAccess value) i,output_access_byte_resolves value i⟩
  apply ByteGraph.observer_value_of_latest _ (g).po ((g).wgmmaAwareCause barriers (delayedMatching n))
    laws.sources laws.values laws.writeBeforeRead id (12+n) ⟨2,i.val⟩
    (values ⟨2,i.val⟩) (integerBytes 8 value i) hr
    (actual_untainted profile n value values rf co sc barriers id _) hw
  · intro written hwrite
    have hp : (outputAccess value).atPhysical memory.layout ⟨2,i.val⟩ written := by
      rcases actual_write_cases profile n value values rf co sc (12+n) ⟨2,i.val⟩ written hwrite with
        ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,hp⟩
      · omega
      · omega
      · exact hp
    exact output_payload_unique value i written hp
  · exact output_store_to_observer profile n value values rf co sc barriers id (outputSite i) hs he
      ⟨2,i.val⟩ _ hphysical rfl
  · intro source hsource
    cases source with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 ⟨2,i.val⟩ (12+n) _ hw)
    | event write =>
      obtain ⟨written,hwrite⟩ := hsource
      have hid := output_writer_unique profile n value values rf co sc write ⟨2,i.val⟩ written rfl hwrite
      subst write
      exact Or.inl rfl

theorem polled_observed_output_zero (barriers : BarrierMatching)
    (laws : (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers (delayedMatching n)))
    (i : Fin 8) :
    (pollingObservedExecution profile n value values).observe ⟨2,i.val⟩ = .bits 0 := by
  have enabled := laws (actual_no_mixed_size_race profile n value values rf co sc barriers)
  have hv := polled_load_value_from_enabled_laws profile n value values rf co sc barriers enabled
  have hout := output_matches_actual_store profile n value values rf co sc barriers enabled i
  rw [(pollingObservedExecution profile n value values).observe_allocated 0 (BitVec.ofNat 64 i.val)
    ⟨2,i.val⟩ (output_site_resolves i)]
  simpa [hv,integerBytes,bitBytes,pollingObservedExecution] using hout

theorem polled_descriptor_frame (barriers : BarrierMatching)
    (laws : (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers (delayedMatching n)))
    (i : Fin 128) :
    (pollingObservedExecution profile n value values).observe ⟨0,i.val⟩ = initialBytes ⟨0,i.val⟩ := by
  have enabled := laws (actual_no_mixed_size_race profile n value values rf co sc barriers)
  have hs : observationSite i ∈ observationSites :=
    List.mem_append_right _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  obtain ⟨id,he,hr⟩ := actual_observer_read profile n value values rf co sc (observationSite i) hs
  have hframe : values ⟨0,i.val⟩ = initialBytes ⟨0,i.val⟩ :=
    ByteGraph.observer_value_of_no_write _ (g).po ((g).wgmmaAwareCause barriers (delayedMatching n))
      enabled.sources enabled.values id ⟨0,i.val⟩ (values ⟨0,i.val⟩) hr
      (actual_untainted profile n value values rf co sc barriers id _)
      (by
        intro write written hw
        rcases actual_write_location profile n value values rf co sc write ⟨0,i.val⟩ written hw with
          ⟨_,h,_⟩ | ⟨_,h,_,_⟩ | ⟨_,h,_⟩ <;> cases h)
  rw [(pollingObservedExecution profile n value values).observe_allocated 0
    (BitVec.ofNat 64 (256+i.val)) ⟨0,i.val⟩ (descriptor_site_resolves i)]
  exact hframe

theorem polled_nonzero_load_is_excluded (barriers : BarrierMatching)
    (hne : value ≠ 0) :
    ¬ (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers (delayedMatching n)) := by
  intro laws
  exact hne (polled_load_value_from_memory_axioms profile n value values rf co sc barriers laws)
end Values
#print axioms polled_observed_output_zero
#print axioms polled_descriptor_frame
end PollingValues
end PTX.Tests.TmaConsumer

namespace PTX.Tests.TmaConsumer
open PTX.Model PTX.Tests.TmaDataExecution

/-- This fixture uses a signed -2 x-coordinate. Its successful ordinary-byte
TMA form can only have eight-byte elements by the real origin-alignment check.
This is a consequence for this kernel, not a restriction on the common ISA. -/
theorem successful_tma_eight_byte_elements (s next : MachineState) (O : Oracle)
    (h : s.evalTma2D geometry coord memory O spec = .ok next) :
    ∃ map, MachineState.readTensorMap2D O s.query = .ok map ∧
      map.element.bytes=8 := by
  obtain ⟨map,x,y,firstDataQuery,⟨descriptorAddress,pointer,input⟩,_,_,hx,_,ha⟩ :=
    MachineState.evalTma2D_checked_inputs s next geometry coord memory O spec h
  have hm:=(MachineState.readTensorMapInput_ordinary_success memory (geometry.threadId coord)
    O s.query .generic descriptorAddress map firstDataQuery (by rfl) input).1
  have hex : x=BitVec.ofInt 32 (-2) := by
    simpa [spec,MachineState.operand,MachineState.bits,bind,Except.bind] using hx.symm
  subst x
  have hx : (BitVec.ofInt 32 (-2)).toInt = -2 := by decide
  rw [hx] at ha
  refine ⟨map,hm,?_⟩
  cases he : map.element
  all_goals try { norm_num [he,TensorElementType.bytes] at ha }
  all_goals norm_num [he,TensorElementType.bytes]

#print axioms successful_tma_eight_byte_elements
end PTX.Tests.TmaConsumer

namespace PTX.Tests.TmaConsumer.UnknownMap
open PTX.Model PTX.Tests.TmaDataExecution PTX.Tests.TmaConsumer

def seed (query : Nat) (events : List (Event SymbolicByte)) : MachineState :=
  {afterArrive with pc := 3,query := query,instruction := 4,events := events}

theorem successful_tma_seed (O : Oracle) (next : MachineState)
    (h : afterArrive.evalTma2D geometry coord memory O spec=.ok next) :
    next=seed next.query next.events := by
  have frame := MachineState.evalTma2D_control_frame afterArrive next geometry coord memory O spec h
  have backing:=MachineState.evalTma2D_integer16Backing afterArrive next geometry coord memory O spec h
  rcases next with ⟨pc,registers,query,instruction,events,status,backingWords⟩
  change backingWords=afterArrive.integer16Backing at backing
  subst backingWords
  change pc=3 ∧ instruction=4 ∧ registers=afterArrive.registers ∧ status=.running at frame
  rcases frame with ⟨rfl,rfl,rfl,rfl⟩
  rfl

theorem run_two_unconditional (profile : MachineProfile) (O : Oracle) :
    MachineState.run program geometry coord profile memory O 2=afterArrive := by
  change MachineState.tick program geometry coord profile memory O
    (MachineState.tick program geometry coord profile memory O state)=afterArrive
  have h1 : MachineState.tick program geometry coord profile memory O state=afterInit := by
    change state.step geometry coord profile memory O ⟨none,.mbarrier initializeSpec⟩=afterInit
    simp only [MachineState.step,MachineState.evalOpcode,initialize_any_oracle O]
    rfl
  rw [h1]
  change afterInit.step geometry coord profile memory O ⟨none,.mbarrier arriveSpec⟩=afterArrive
  simp only [MachineState.step,MachineState.evalOpcode,arrive_any_oracle O]
  rfl

theorem run_three_result (profile : MachineProfile) (O : Oracle) :
    MachineState.run program geometry coord profile memory O 3 =
      match afterArrive.evalTma2D geometry coord memory O spec with
      | .ok next => next
      | .error fault => {afterArrive with status := .fault fault} := by
  change MachineState.tick program geometry coord profile memory O
    (MachineState.run program geometry coord profile memory O 2)=_
  rw [run_two_unconditional]
  change afterArrive.step geometry coord profile memory O ⟨none,.tma2D spec⟩=_
  rfl

def pollState (q : Nat) (events : List (Event SymbolicByte)) (n : Nat) : MachineState :=
  {seed q events with pc := 3,query := q+n,instruction := 4+2*n,registers := (if n=0 then (seed q events).registers else put (seed q events).registers 0 (some (.predicate false))),events := events++(List.range n).map failedWait}
def reachedLoadState (q : Nat) (events : List (Event SymbolicByte)) (n : Nat) : MachineState :=
  (waitResult (pollState q events n) true).advance
def afterLoad (q : Nat) (events : List (Event SymbolicByte)) (n : Nat) (v : BitVec 64) : MachineState :=
  polledLoadResult (reachedLoadState q events n) v
def afterStore (q : Nat) (events : List (Event SymbolicByte)) (n : Nat) (v : BitVec 64) : MachineState :=
  polledStoreResult (afterLoad q events n v) v
def afterExit (q : Nat) (events : List (Event SymbolicByte)) (n : Nat) (v : BitVec 64) : MachineState :=
  {(afterStore q events n v).advance with status := .exited,events := (afterStore q events n v).events++[⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩]}

theorem poll_zero (q : Nat) (events : List (Event SymbolicByte)) :
    pollState q events 0=seed q events := by
  simp [pollState,seed]

theorem failed_iteration (q : Nat) (events : List (Event SymbolicByte)) (i : Nat) :
    {(waitResult (pollState q events i) false).advance with pc := 3}=pollState q events (i+1) := by
  have emptyBacking : afterArrive.integer16Backing 0=none := rfl
  have emptySeedBacking : (seed q events).integer16Backing 0=none := rfl
  cases i with
  | zero =>
    simp [pollState,seed,emptyBacking,waitResult,MachineState.advance,MachineState.write,failedWait,List.append_assoc]
  | succ i =>
    simp [waitResult,pollState,emptySeedBacking,MachineState.advance,MachineState.write,
      List.range_succ,List.map_append,List.map_singleton,List.append_assoc,
      failedWait,Nat.mul_add,Nat.add_assoc]
    funext reg
    by_cases h : reg=0 <;> simp [put,h]

theorem poll_wait_outcomes (profile : MachineProfile) (O : Oracle) (q : Nat)
    (events : List (Event SymbolicByte)) (n : Nat) :
    (∃ b, MachineState.tick program geometry coord profile memory O (pollState q events n)=
      waitResult (pollState q events n) b) ∨
    (MachineState.tick program geometry coord profile memory O (pollState q events n)).status=.fault .oracleType := by
  change (∃ b,(pollState q events n).step geometry coord profile memory O ⟨none,.mbarrier waitSpec⟩=
      waitResult (pollState q events n) b) ∨
    ((pollState q events n).step geometry coord profile memory O ⟨none,.mbarrier waitSpec⟩).status=_
  have hs : (pollState q events n).status=.running := rfl
  simp only [MachineState.step,hs,MachineState.evalOpcode,wait_eval_total]
  cases h : O (pollState q events n).query with
  | scalar val => cases val with
    | predicate b => exact Or.inl ⟨b,rfl⟩
    | bits _ _ | real _ _ | packedReal _ _ _ => exact Or.inr rfl
  | tensorMap2D _ | bytes _ _ | permutation _ _ => exact Or.inr rfl

theorem poll_branch_tick (profile : MachineProfile) (O : Oracle) (q : Nat)
    (events : List (Event SymbolicByte)) (n : Nat) (b : Bool) :
    MachineState.tick program geometry coord profile memory O (waitResult (pollState q events n) b)=
      (waitResult (pollState q events n) b).step geometry coord profile memory O
        ⟨some ⟨0,true⟩,.scalar (.branch 3)⟩ := by
  rfl

theorem reached_load_outcomes (profile : MachineProfile) (O : Oracle) (q : Nat)
    (events : List (Event SymbolicByte)) (n : Nat) :
    (∃ v,MachineState.tick program geometry coord profile memory O (reachedLoadState q events n)=
      afterLoad q events n v) ∨
    (MachineState.tick program geometry coord profile memory O (reachedLoadState q events n)).status=.fault .oracleType := by
  change (∃ v,(reachedLoadState q events n).step geometry coord profile memory O ⟨none,.load loadSpec⟩=
      afterLoad q events n v) ∨
    ((reachedLoadState q events n).step geometry coord profile memory O ⟨none,.load loadSpec⟩).status=_
  rcases load_eval_total (reachedLoadState q events n) O with ⟨v,_,he⟩ | he
  · left
    refine ⟨v,?_⟩
    simp only [MachineState.step,MachineState.evalOpcode,he]
    rfl
  · right
    simp only [MachineState.step,MachineState.evalOpcode,he]
    rfl

theorem store_tick (profile : MachineProfile) (O : Oracle) (q : Nat)
    (events : List (Event SymbolicByte)) (n : Nat) (v : BitVec 64) :
    MachineState.tick program geometry coord profile memory O (afterLoad q events n v)=
      afterStore q events n v := by
  change (afterLoad q events n v).step geometry coord profile memory O ⟨none,.store storeSpec⟩=_
  have hr : (afterLoad q events n v).registers 1=some (.bits 64 v) := by
    simp [afterLoad,polledLoadResult,MachineState.write,put]
  simp only [MachineState.step,MachineState.evalOpcode,polled_store_eval _ v hr]
  rfl

theorem exit_tick (profile : MachineProfile) (O : Oracle) (q : Nat)
    (events : List (Event SymbolicByte)) (n : Nat) (v : BitVec 64) :
    MachineState.tick program geometry coord profile memory O (afterStore q events n v)=
      afterExit q events n v := by
  change (afterStore q events n v).step geometry coord profile memory O ⟨none,.scalar .exit⟩=_
  have hs : (afterStore q events n v).status=.running := rfl
  have hi : (afterStore q events n v).instruction=8+2*n := by
    dsimp [afterStore,polledStoreResult,afterLoad,polledLoadResult,reachedLoadState,
      waitResult,pollState,MachineState.advance,MachineState.write]
    omega
  simp only [MachineState.step,hs,MachineState.evalOpcode,MachineState.evalScalar]
  simp [afterExit,hi,thread,pure,Except.pure,MachineState.advance]

#print axioms successful_tma_seed
#print axioms failed_iteration
def TailShape (q : Nat) (events : List (Event SymbolicByte)) (s : MachineState) : Prop :=
  (∃ n,s=pollState q events n) ∨
  (∃ n b,s=waitResult (pollState q events n) b) ∨
  (∃ n,s=reachedLoadState q events n) ∨
  (∃ n v,s=afterLoad q events n v) ∨
  (∃ n v,s=afterStore q events n v) ∨
  (∃ n v,s=afterExit q events n v) ∨
  (∃ fault,s.status=.fault fault)

theorem tail_tick (profile : MachineProfile) (O : Oracle) (q : Nat)
    (events : List (Event SymbolicByte)) (s : MachineState) (shape : TailShape q events s) :
    TailShape q events (MachineState.tick program geometry coord profile memory O s) := by
  unfold TailShape at shape ⊢
  rcases shape with ⟨n,h⟩ | ⟨n,b,h⟩ | ⟨n,h⟩ | ⟨n,v,h⟩ | ⟨n,v,h⟩ | ⟨n,v,h⟩ | ⟨fault,h⟩
  · subst s
    rcases poll_wait_outcomes profile O q events n with ⟨b,he⟩ | he
    · rw [he]
      exact Or.inr (Or.inl ⟨n,b,rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨.oracleType,he⟩))))))
  · subst s
    rw [poll_branch_tick]
    cases b with
    | false =>
      rw [wait_false_branch _ profile O (by rfl),failed_iteration]
      exact Or.inl ⟨n+1,rfl⟩
    | true =>
      rw [wait_true_branch _ profile O (by rfl)]
      exact Or.inr (Or.inr (Or.inl ⟨n,rfl⟩))
  · subst s
    rcases reached_load_outcomes profile O q events n with ⟨v,he⟩ | he
    · rw [he]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n,v,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨.oracleType,he⟩))))))
  · subst s
    rw [store_tick]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,v,rfl⟩))))
  · subst s
    rw [exit_tick]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,v,rfl⟩)))))
  · subst s
    rw [MachineState.tick_exited _ _ _ _ _ _ _ (by rfl)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n,v,rfl⟩)))))
  · rw [MachineState.tick_fault _ _ _ _ _ _ _ fault h]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨fault,h⟩))))))

theorem tail_exited_normal_form (q : Nat) (events : List (Event SymbolicByte)) (s : MachineState)
    (shape : TailShape q events s) (complete : s.status=.exited) :
    ∃ n v,s=afterExit q events n v := by
  unfold TailShape at shape
  rcases shape with ⟨n,h⟩ | ⟨n,b,h⟩ | ⟨n,h⟩ | ⟨n,v,h⟩ | ⟨n,v,h⟩ | ⟨n,v,h⟩ | ⟨fault,h⟩
  all_goals try { rw [h] at complete; cases complete }
  exact ⟨n,v,h⟩

theorem complete_run_unknown_map_normal_form (profile : MachineProfile) (O : Oracle) (steps : Nat)
    (complete : (MachineState.run program geometry coord profile memory O steps).status=.exited) :
    ∃ q events n v,
      afterArrive.evalTma2D geometry coord memory O spec=.ok (seed q events) ∧
      MachineState.run program geometry coord profile memory O steps=afterExit q events n v := by
  rcases steps with _ | (_ | (_ | steps))
  · cases complete
  · have h1 : MachineState.run program geometry coord profile memory O 1=afterInit := by
      change state.step geometry coord profile memory O ⟨none,.mbarrier initializeSpec⟩=afterInit
      simp only [MachineState.step,MachineState.evalOpcode,initialize_any_oracle O]
      rfl
    rw [h1] at complete
    cases complete
  · rw [run_two_unconditional] at complete
    cases complete
  · have hindex : steps+1+1+1=3+steps := by omega
    cases htma : afterArrive.evalTma2D geometry coord memory O spec with
    | error fault =>
      have h3 : MachineState.run program geometry coord profile memory O 3=
          {afterArrive with status := .fault fault} := by
        rw [run_three_result,htma]
      have hf : (MachineState.run program geometry coord profile memory O 3).status=.fault fault := by
        rw [h3]
      have hfreeze := MachineState.run_after_fault program geometry coord profile memory O 3 steps fault hf
      rw [hindex,hfreeze,h3] at complete
      cases complete
    | ok next =>
      have hseed := successful_tma_seed O next htma
      have h3 : MachineState.run program geometry coord profile memory O 3=seed next.query next.events := by
        rw [run_three_result,htma]
        exact hseed
      have hinv : ∀ k,TailShape next.query next.events
          (MachineState.run program geometry coord profile memory O (3+k)) := by
        intro k
        induction k with
        | zero =>
          rw [Nat.add_zero,h3]
          exact Or.inl ⟨0,(poll_zero next.query next.events).symm⟩
        | succ k ih => exact tail_tick profile O next.query next.events _ ih
      have hc : (MachineState.run program geometry coord profile memory O (3+steps)).status=.exited := by
        simpa only [hindex] using complete
      obtain ⟨n,v,he⟩ := tail_exited_normal_form next.query next.events _ (hinv steps) hc
      refine ⟨next.query,next.events,n,v,?_,?_⟩
      · exact congrArg Except.ok hseed
      · simpa only [hindex] using he

#print axioms tail_tick
#print axioms complete_run_unknown_map_normal_form

def rawEvents (events : List (Event SymbolicByte)) (n : Nat) (v : BitVec 64) : List (Event SymbolicByte) :=
  events++(List.range n).map failedWait++
    [controlEvent (4+2*n) .acquire (waitRecord true),
     polledLoadEvent (6+2*n) v,polledStoreEvent (7+2*n) v,
     ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩]

theorem exit_events (q : Nat) (events : List (Event SymbolicByte)) (n : Nat) (v : BitVec 64) :
    (afterExit q events n v).events=rawEvents events n v := by
  have hload : (reachedLoadState q events n).instruction=6+2*n := by
    dsimp [reachedLoadState,waitResult,pollState,MachineState.advance,MachineState.write]
    omega
  have hstore : (afterLoad q events n v).instruction=7+2*n := by
    dsimp [afterLoad,polledLoadResult,MachineState.advance,MachineState.write]
    rw [hload]
    omega
  change ((afterLoad q events n v).events++
    [polledStoreEvent (afterLoad q events n v).instruction v])++
    [⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩]=_
  rw [hstore]
  change (((reachedLoadState q events n).events++
    [polledLoadEvent (reachedLoadState q events n).instruction v])++
    [polledStoreEvent (7+2*n) v])++[⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩]=_
  rw [hload]
  change (((events++(List.range n).map failedWait)++
    [controlEvent (4+2*n) .acquire (waitRecord true)])++
    [polledLoadEvent (6+2*n) v])++[polledStoreEvent (7+2*n) v]++
    [⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩]=_
  simp [rawEvents,List.append_assoc]

theorem complete_run_events_without_map_assumption (profile : MachineProfile) (O : Oracle) (steps : Nat)
    (complete : (MachineState.run program geometry coord profile memory O steps).status=.exited) :
    ∃ q events n v,
      afterArrive.evalTma2D geometry coord memory O spec=.ok (seed q events) ∧
      (MachineState.run program geometry coord profile memory O steps).events=rawEvents events n v := by
  obtain ⟨q,events,n,v,htma,hstate⟩ := complete_run_unknown_map_normal_form profile O steps complete
  exact ⟨q,events,n,v,htma,congrArg MachineState.events hstate |>.trans (exit_events q events n v)⟩

theorem complete_candidate_events_without_map_assumption (profile : MachineProfile)
    (e : ExecutionCandidate (kernel profile)) (complete : e.Complete) :
    ∃ q events n v,
      afterArrive.evalTma2D geometry coord memory (e.oracle coord) spec=.ok (seed q events) ∧
      e.events=rawEvents events n v := by
  obtain ⟨q,events,n,v,htma,he⟩ := complete_run_events_without_map_assumption profile
    (e.oracle coord) (e.steps coord) (complete coord)
  refine ⟨q,events,n,v,htma,?_⟩
  change geometry.threadCoords.flatMap (fun t : ThreadCoord geometry =>
    (MachineState.run program geometry t profile memory (e.oracle t) (e.steps t)).events)=_
  have ht : geometry.threadCoords=[coord] := rfl
  rw [ht,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact he

#print axioms complete_candidate_events_without_map_assumption

end PTX.Tests.TmaConsumer.UnknownMap

namespace PTX.Tests.TmaConsumer.ArbitraryMatching
open PTX.Model

def phaseLife : Bool → Bool → MBarrierLife
  | false,false => ⟨0,some ⟨.v0,0,0,1,1,0,false,0⟩,fun _ => none⟩
  | true,false => ⟨0,some ⟨.v0,0,0,1,0,16,false,0⟩,fun _ => none⟩
  | false,true => ⟨0,some ⟨.v0,0,0,1,1,-16,false,0⟩,fun _ => none⟩
  | true,true => ⟨0,some ⟨.v0,1,1,1,1,0,false,0⟩,fun phase => if phase=0 then some (false,0) else none⟩

def waitOperation (success : Bool) : MBarrierOperation :=
  .wait ⟨.primary,.parity 0,success,none⟩

theorem phase_initialize :
    MBarrierLife.initial.apply 0 (.initialize .v0 1)=.ok (phaseLife false false) := rfl

theorem phase_arrive (completed : Bool) :
    (phaseLife false completed).apply 0 (.update (.arrive 1 false 16 false) none)=
      .ok (phaseLife true completed) := by
  cases completed <;> rfl

theorem phase_complete (arrived : Bool) :
    (phaseLife arrived false).apply 0 (.update (.completeTx 16) none)=
      .ok (phaseLife arrived true) := by
  cases arrived <;> rfl

theorem phase_wait_zero (arrived completed : Bool) :
    (phaseLife arrived completed).apply 0 (waitOperation (arrived && completed))=
      .ok (phaseLife arrived completed) := by
  cases arrived <;> cases completed <;> rfl

#print axioms phase_arrive
#print axioms phase_complete
theorem phase_wait_necessary (arrived completed success : Bool) (phase : Nat) (next : MBarrierLife)
    (h : (phaseLife arrived completed).apply phase (waitOperation success)=.ok next) :
    phase=0 ∧ success=(arrived && completed) ∧ next=phaseLife arrived completed := by
  obtain ⟨state,ha,hcheck,hnext⟩ := MBarrierLife.apply_wait_state
    (phaseLife arrived completed) next phase ⟨.primary,.parity 0,success,none⟩ h
  have hp : state.primary=(if arrived && completed then 1 else 0) := by
    cases arrived <;> cases completed <;> simp only [phaseLife] at ha
    all_goals cases ha
    all_goals rfl
  obtain ⟨hpar,hor⟩ := MBarrierLife.primary_wait_check_result
    (phaseLife arrived completed) state phase ⟨.primary,.parity 0,success,none⟩ rfl hcheck
  have hvalid : phase%2=0 := by
    have heq : (0:Nat)=phase%2 := by simpa [MBarrierWaitRecord.targetParityValid] using hpar
    exact heq.symm
  have hpair : phase=0 ∧ success=(arrived && completed) := by
    cases haFlag : arrived && completed with
    | false =>
      simp only [haFlag,Bool.false_eq_true,↓reduceIte] at hp
      rcases hor with ⟨hphase,hs⟩ | ⟨hphase,hs⟩
      · exact ⟨hphase.trans hp,hs⟩
      · omega
    | true =>
      simp only [haFlag,↓reduceIte] at hp
      rcases hor with ⟨hphase,hs⟩ | ⟨hphase,hs⟩
      · have hphase : phase=1 := hphase.trans hp
        rw [hphase] at hvalid
        cases hvalid
      · have hphase : phase=0 := by omega
        exact ⟨hphase,hs⟩
  exact ⟨hpair.1,hpair.2,hnext⟩

theorem phase_true_wait_requires_both_updates (arrived completed : Bool) (phase : Nat) (next : MBarrierLife)
    (h : (phaseLife arrived completed).apply phase (waitOperation true)=.ok next) :
    arrived=true ∧ completed=true := by
  have hstate := (phase_wait_necessary arrived completed true phase next h).2.1
  cases arrived <;> cases completed <;> cases hstate <;> exact ⟨rfl,rfl⟩

theorem phase_false_wait_precedes_completion (arrived completed : Bool) (phase : Nat) (next : MBarrierLife)
    (h : (phaseLife arrived completed).apply phase (waitOperation false)=.ok next) :
    ¬(arrived=true ∧ completed=true) := by
  have hstate := (phase_wait_necessary arrived completed false phase next h).2.1
  rintro ⟨ha,hc⟩
  subst arrived
  subst completed
  cases hstate

#print axioms phase_wait_necessary
#print axioms phase_true_wait_requires_both_updates

end PTX.Tests.TmaConsumer.ArbitraryMatching

namespace PTX.Tests.TmaConsumer
open PTX.Model PTX.Tests.TmaDataExecution

theorem global_site_resolved_shape (site : GlobalObservationSite)
    (hg : ∃ device,site.address.space=.global device)
    (hr : memory.layout site.address=some site.physical) :
    site.address.space=.global 0 ∧
      ((site.address.offset.toNat<8 ∧ site.physical=⟨2,site.address.offset.toNat⟩) ∨
       (256 ≤ site.address.offset.toNat ∧ site.address.offset.toNat<384 ∧
         site.physical=⟨0,site.address.offset.toNat-256⟩)) := by
  rcases site with ⟨⟨space,offset⟩,physical⟩
  obtain ⟨device,rfl⟩ := hg
  cases device with
  | zero =>
    simp only [memory,PTX.Tests.TmaDataExecution.memory] at hr
    split at hr
    · rename_i hsmall
      cases hr
      exact ⟨rfl,Or.inl ⟨hsmall,rfl⟩⟩
    · split at hr
      · rename_i hdesc
        cases hr
        exact ⟨rfl,Or.inr ⟨hdesc.1,hdesc.2,rfl⟩⟩
      · cases hr
  | succ device =>
    simp [memory,PTX.Tests.TmaDataExecution.memory] at hr

theorem fixture_global_layout_injective (a b : ByteAddress) (physical : PhysicalByte)
    (hga : ∃ device,a.space=.global device) (hgb : ∃ device,b.space=.global device)
    (ha : memory.layout a=some physical) (hb : memory.layout b=some physical) : a=b := by
  have hsa := global_site_resolved_shape ⟨a,physical⟩ hga ha
  have hsb := global_site_resolved_shape ⟨b,physical⟩ hgb hb
  dsimp only at hsa hsb
  have hoff : a.offset.toNat=b.offset.toNat := by
    rcases hsa.2 with ⟨_,hpa⟩ | ⟨ha0,ha1,hpa⟩ <;>
      rcases hsb.2 with ⟨_,hpb⟩ | ⟨hb0,hb1,hpb⟩
    all_goals
      have he := hpa.symm.trans hpb
      have ho := congrArg PhysicalByte.offset he
      have hal := congrArg PhysicalByte.allocation he
      dsimp at ho hal
      omega
  rcases a with ⟨sa,oa⟩
  rcases b with ⟨sb,ob⟩
  have hspaceA : sa=.global 0 := hsa.1
  have hspaceB : sb=.global 0 := hsb.1
  have hbits : oa=ob := BitVec.eq_of_toNat_eq hoff
  subst sa
  subst sb
  subst ob
  rfl

theorem every_domain_output_site (domain : GlobalObservationDomain memory.layout) (i : Fin 8) :
    outputSite i ∈ domain.sites := by
  have hm := domain.covers 0 (BitVec.ofNat 64 i.val) ⟨2,i.val⟩ (output_site_resolves i)
  obtain ⟨site,hs,hp⟩ := List.mem_map.mp hm
  have hr := domain.resolved site hs
  rw [hp] at hr
  have ha := fixture_global_layout_injective site.address (outputSite i).address ⟨2,i.val⟩
    (domain.global site hs) ⟨0,rfl⟩ hr (output_site_resolves i)
  have heq : site=outputSite i := by
    rcases site with ⟨address,physical⟩
    change address=(outputSite i).address at ha
    change physical=(outputSite i).physical at hp
    cases ha
    cases hp
    rfl
  exact heq ▸ hs

theorem every_domain_descriptor_site (domain : GlobalObservationDomain memory.layout) (i : Fin 128) :
    observationSite i ∈ domain.sites := by
  have hm := domain.covers 0 (BitVec.ofNat 64 (256+i.val)) ⟨0,i.val⟩ (descriptor_site_resolves i)
  obtain ⟨site,hs,hp⟩ := List.mem_map.mp hm
  have hr := domain.resolved site hs
  rw [hp] at hr
  have ha := fixture_global_layout_injective site.address (observationSite i).address ⟨0,i.val⟩
    (domain.global site hs) ⟨0,rfl⟩ hr (descriptor_site_resolves i)
  have heq : site=observationSite i := by
    rcases site with ⟨address,physical⟩
    change address=(observationSite i).address at ha
    change physical=(observationSite i).physical at hp
    cases ha
    cases hp
    rfl
  exact heq ▸ hs

#print axioms fixture_global_layout_injective
#print axioms every_domain_output_site
#print axioms every_domain_descriptor_site
end PTX.Tests.TmaConsumer

namespace PTX.Tests.TmaConsumer
open PTX.Model PTX.Tests.TmaDataExecution

def mapDescriptorAccess (map : TensorMap2D) : MemoryAccess SymbolicByte :=
  ⟨descriptorAccess.footprint,fun i => .tensorMapFragment map i⟩
def mapDescriptorEvent (map : TensorMap2D) : Event SymbolicByte :=
  ⟨.asynchronous thread 3 1 0,
    .memory ⟨.gpuThread thread,.load,⟨.weak,none,.tensormap⟩,some (mapDescriptorAccess map),none⟩⟩

theorem map_descriptor_access_valid (map : TensorMap2D) :
    MachineState.makeMemoryAccess memory thread .generic 256
      ⟨128,by decide,fun i => .tensorMapFragment map i⟩ 64=.ok (mapDescriptorAccess map) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .generic 256 _ 64 ⟨.global 0,256⟩
  all_goals first
    | exact (by decide : memory.addressing.resolve thread .generic 256=some ⟨.global 0,256⟩)
    | exact (by decide : 0<64)
    | exact (by decide : (256#64).toNat%64=0)
    | exact (by decide : (256#64).toNat+128 ≤ 2^64)
    | (unfold AddressModel.footprintMatches
       exact (by decide : ∀ i : Fin 128,
         memory.addressing.resolve thread .generic (256+BitVec.ofNat 64 i.val)=
           some (descriptorAccess.footprint.byteAt i)))
    | exact (by decide : ∀ i : Fin 128,
        (memory.layout (descriptorAccess.footprint.byteAt i)).isSome)


theorem map_descriptor_read_actual (map : TensorMap2D) :
    afterArrive.tensorMapRead geometry coord memory spec map=.ok (mapDescriptorEvent map) := by
  have hd := map_descriptor_access_valid map
  dsimp [thread] at hd
  simp [MachineState.tensorMapRead,spec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.bits,hd,mapDescriptorAccess,mapDescriptorEvent,
    descriptorAccess,afterArrive,afterInit,state,MachineState.initial,MachineState.advance,
    pure,bind,Except.bind,Except.pure]
  rfl

theorem map_barrier_address_actual (map : TensorMap2D) :
    afterArrive.mbarrierAddress geometry coord memory
      ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
        .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=.ok barrierAddress := by
  have hb := barrier_access_valid
  dsimp [thread] at hb
  simp [MachineState.mbarrierAddress,spec,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,MachineState.bits,MBarrierInstruction.targetOwnerValid,hb,
    barrierAccess,barrierAddress,thread,pure,bind,Except.bind,Except.pure]

theorem unknown_seed_tma_inventory (O : Oracle) (query : Nat) (events : List (Event SymbolicByte))
    (h : afterArrive.evalTma2D geometry coord memory O spec=.ok (UnknownMap.seed query events)) :
    ∃ map effects,
      MachineState.readTensorMap2D O 0=.ok map ∧ map.element.bytes=8 ∧
      afterArrive.tma2DElements geometry coord memory O spec map (-2) 0 0=.ok (query,effects) ∧
      events=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,q,firstDataQuery,
    ⟨descriptorAddress,pointer,input⟩,hx,hy,hd,hb,hdesc,he,hev,hq⟩ :=
    MachineState.evalTma2D_inputs_and_data_provenance afterArrive (UnknownMap.seed query events)
      geometry coord memory O spec h
  obtain ⟨hm,seed⟩:=MachineState.readTensorMapInput_ordinary_success memory (geometry.threadId coord)
    O afterArrive.query .generic descriptorAddress map firstDataQuery (by rfl) input
  rw [seed] at he
  have hxeq : x=BitVec.ofInt 32 (-2) := by
    simpa [spec,MachineState.operand,MachineState.bits,bind,Except.bind] using hx.symm
  have hyeq : y=0 := by
    simpa [spec,MachineState.operand,MachineState.bits,bind,Except.bind] using hy.symm
  have hdeq : destination=0 := by
    simpa [spec,MachineState.memoryPointer,MachineState.pointerBits,MachineState.operand,
      MachineState.bits,bind,Except.bind,pure,Except.pure] using hd.symm
  subst x
  subst y
  subst destination
  have hbeq : barrier=barrierAddress :=
    Except.ok.inj (hb.symm.trans (map_barrier_address_actual map))
  subst barrier
  have hdesceq : descriptor=mapDescriptorEvent map :=
    Except.ok.inj (hdesc.symm.trans (map_descriptor_read_actual map))
  subst descriptor
  change query=q at hq
  subst q
  change afterArrive.tma2DElements geometry coord memory O spec map (-2) 0 0=.ok (query,effects) at he
  change events=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects at hev
  change MachineState.readTensorMap2D O 0=.ok map at hm
  obtain ⟨map',hm',hwidth⟩ := successful_tma_eight_byte_elements afterArrive (UnknownMap.seed query events) O h
  have hmap : map=map' := Except.ok.inj (hm.symm.trans hm')
  subst map'
  exact ⟨map,effects,hm,hwidth,he,hev⟩

theorem unknown_seed_data_access_shape (O : Oracle) (query : Nat)
    (events : List (Event SymbolicByte))
    (h : afterArrive.evalTma2D geometry coord memory O spec=.ok (UnknownMap.seed query events)) :
    ∃ map effects,
      MachineState.readTensorMap2D O 0=.ok map ∧
      events=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects ∧
      ∀ event ∈ effects,∀ operation access,
        event.memory?=some operation →
        (operation.read=some access ∨ operation.write=some access) →
        access.footprint.size=8 ∧ access.footprint.base.toNat%8=0 := by
  obtain ⟨map,effects,hm,hwidth,he,hev⟩ := unknown_seed_tma_inventory O query events h
  refine ⟨map,effects,hm,hev,?_⟩
  intro event hin operation access hmem hfacet
  have hshape := MachineState.tma2DElements_access_shape afterArrive geometry coord memory O spec map
    (-2) 0 0 query effects event operation access he hin hmem hfacet
  simpa [hwidth] using hshape

#print axioms unknown_seed_tma_inventory
#print axioms unknown_seed_data_access_shape
end PTX.Tests.TmaConsumer

namespace PTX.Tests.TmaConsumer.UnknownGraph
open PTX.Model PTX.Tests.TmaDataExecution PTX.Tests.TmaConsumer

def dataPrefix (map : TensorMap2D) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch,.boundary .kernelStart⟩]++afterArrive.events++
    [⟨.program ⟨thread,3,0,0⟩,
       .asyncIssue ⟨⟨thread,3,0⟩,.mbarrier barrierAddress map.transferBytes⟩⟩,
     ⟨.program ⟨thread,3,1,0⟩,.asyncIssue ⟨⟨thread,3,1⟩,.group .bulkCopy⟩⟩,
     mapDescriptorEvent map]
def copyCompleteEvent (map : TensorMap2D) : Event SymbolicByte :=
  ⟨.asynchronous thread 3 0 (2*map.elements+1),
    .mbarrier ⟨barrierAddress,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩

theorem data_prefix_length (map : TensorMap2D) : (dataPrefix map).length=7 := by
  simp [dataPrefix,afterArrive,afterInit,state,MachineState.initial,MachineState.advance]

theorem observed_events_from_seed (profile : MachineProfile) (e : ObservedExecution (kernel profile))
    (seedEvents : List (Event SymbolicByte)) (n : Nat) (value : BitVec 64)
    (map : TensorMap2D) (effects : List (Event SymbolicByte))
    (hshape : e.execution.events=UnknownMap.rawEvents seedEvents n value)
    (hseed : seedEvents=afterArrive.events++
      tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects) :
    e.events=dataPrefix map++effects++[copyCompleteEvent map]++
      (List.range n).map failedWait++pollingTail n value++e.observerEvents := by
  change ([⟨.boundary geometry.launch,.boundary .kernelStart⟩]++e.execution.events++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++e.observerEvents)=_
  rw [hshape]
  simp [UnknownMap.rawEvents,hseed,tma2DEvents,dataPrefix,copyCompleteEvent,pollingTail,List.append_assoc]

section ActualGraph
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile))
  (seedEvents : List (Event SymbolicByte)) (n : Nat) (value : BitVec 64)
  (map : TensorMap2D) (effects : List (Event SymbolicByte))
  (hshape : e.execution.events=UnknownMap.rawEvents seedEvents n value)
  (hseed : seedEvents=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => e.toGraph rf co sc
include hshape hseed

theorem actual_descriptor_event : (g).event? 6=some (mapDescriptorEvent map) := by
  change e.events[6]?=_
  rw [observed_events_from_seed profile e seedEvents n value map effects hshape hseed]
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by rw [data_prefix_length]; decide)]
  rfl

theorem actual_tail_event (i : Nat) :
    (g).event? (8+effects.length+n+i)=(pollingTail n value++e.observerEvents)[i]? := by
  change e.events[8+effects.length+n+i]?=_
  rw [observed_events_from_seed profile e seedEvents n value map effects hshape hseed]
  let head := dataPrefix map++effects++[copyCompleteEvent map]++(List.range n).map failedWait
  change ((head++pollingTail n value)++e.observerEvents)[8+effects.length+n+i]?=_
  rw [List.append_assoc]
  have hlen : head.length=8+effects.length+n := by
    simp only [head,List.length_append,data_prefix_length,List.length_cons,List.length_nil,
      List.length_map,List.length_range]
    omega
  rw [List.getElem?_append_right (by rw [hlen]; omega),hlen]
  simp only [Nat.add_sub_cancel_left]

end ActualGraph
#print axioms observed_events_from_seed
#print axioms actual_descriptor_event
#print axioms actual_tail_event
theorem prefix_memory_event (map : TensorMap2D) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (he : event ∈ dataPrefix map)
    (hm : event.memory?=some operation) : event=mapDescriptorEvent map := by
  change event ∈ [
    ⟨.boundary geometry.launch,.boundary .kernelStart⟩,
    ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,
    controlEvent 1 .relaxed (.initialize .v0 1),
    controlEvent 2 .release (.update (.arrive 1 false 16 false) none),
    ⟨.program ⟨thread,3,0,0⟩,.asyncIssue ⟨⟨thread,3,0⟩,.mbarrier barrierAddress map.transferBytes⟩⟩,
    ⟨.program ⟨thread,3,1,0⟩,.asyncIssue ⟨⟨thread,3,1⟩,.group .bulkCopy⟩⟩,
    mapDescriptorEvent map] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | cases hm

section MemoryInventory
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile))
  (seedEvents : List (Event SymbolicByte)) (n : Nat) (value : BitVec 64)
  (map : TensorMap2D) (effects : List (Event SymbolicByte))
  (hshape : e.execution.events=UnknownMap.rawEvents seedEvents n value)
  (hseed : seedEvents=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => e.toGraph rf co sc
include hshape hseed

theorem actual_memory_event_form (id : Nat) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte)
    (he : (g).event? id=some event) (hm : event.memory?=some operation) :
    event=mapDescriptorEvent map ∨ event ∈ effects ∨
    event=polledLoadEvent (6+2*n) value ∨ event=polledStoreEvent (7+2*n) value ∨
    (∃ site ∈ e.domain.sites,event=observerEvent geometry.launch site (e.observed site.physical)) := by
  have hin : event ∈ e.events := List.mem_of_getElem? he
  rw [observed_events_from_seed profile e seedEvents n value map effects hshape hseed] at hin
  simp only [List.mem_append,List.mem_singleton] at hin
  rcases hin with (((((hp | hd) | hc) | hf) | ht) | ho)
  · exact Or.inl (prefix_memory_event map event operation hp hm)
  · exact Or.inr (Or.inl hd)
  · subst event
    cases hm
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    cases hm
  · change event ∈ [
      controlEvent (4+2*n) .acquire (waitRecord true),
      polledLoadEvent (6+2*n) value,polledStoreEvent (7+2*n) value,
      ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩,
      ⟨.boundary geometry.launch,.boundary .kernelEnd⟩] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · cases hm
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · cases hm
    · cases hm
  · change event ∈ e.domain.sites.map (fun site =>
      observerEvent geometry.launch site (e.observed site.physical)) at ho
    obtain ⟨site,hs,heq⟩ := List.mem_map.mp ho
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨site,hs,heq.symm⟩)))

end MemoryInventory
#print axioms actual_memory_event_form

section APITailFacts
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile))
  (seedEvents : List (Event SymbolicByte)) (n : Nat) (value : BitVec 64)
  (map : TensorMap2D) (effects : List (Event SymbolicByte))
  (hshape : e.execution.events=UnknownMap.rawEvents seedEvents n value)
  (hseed : seedEvents=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => e.toGraph rf co sc
include hshape hseed

theorem actual_store_event :
    (g).event? (10+effects.length+n)=some (polledStoreEvent (7+2*n) value) := by
  have h := actual_tail_event profile e seedEvents n value map effects hshape hseed rf co sc 2
  have hi : 8+effects.length+n+2=10+effects.length+n := by omega
  rw [hi] at h
  exact h

theorem actual_exit_event :
    (g).event? (11+effects.length+n)=some ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩ := by
  have h := actual_tail_event profile e seedEvents n value map effects hshape hseed rf co sc 3
  have hi : 8+effects.length+n+3=11+effects.length+n := by omega
  rw [hi] at h
  exact h

theorem actual_end_event :
    (g).event? (12+effects.length+n)=some ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ := by
  have h := actual_tail_event profile e seedEvents n value map effects hshape hseed rf co sc 4
  have hi : 8+effects.length+n+4=12+effects.length+n := by omega
  rw [hi] at h
  exact h

theorem output_to_any_observer (barriers : BarrierMatching) (matching : MBarrierMatching) (id : Nat)
    (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)))
    (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (outputAccess value).atPhysical memory.layout byte written)
    (hsite : byte=site.physical) :
    (g).wgmmaAwareCause barriers matching byte (10+effects.length+n) id := by
  obtain ⟨address,hv,hl⟩ := hw
  have hc : (outputAccess value).footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hstore : (g).memory? (10+effects.length+n)=
      some ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (outputAccess value)⟩ := by
    simp [ExecutionGraph.memory?,actual_store_event profile e seedEvents n value map effects hshape hseed rf co sc,
      polledStoreEvent,Event.memory?]
  have hread : (g).memory? id=
      some ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _ => e.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  have hsiteLayout : memory.layout site.address=some byte := by
    simpa [hsite,kernel] using e.domain.resolved site hs
  have hreadContains : (singletonFootprint site.address).contains site.address := by
    simp [Footprint.contains,singletonFootprint]
  have hstoreAddress : (g).accessesAddress (10+effects.length+n) address byte :=
    ⟨hl,_,outputAccess value,hstore,Or.inr rfl,hc⟩
  have hreadAddress : (g).accessesAddress id site.address byte :=
    ⟨hsiteLayout,_,⟨singletonFootprint site.address,fun _ => e.observed site.physical⟩,
      hread,Or.inl rfl,hreadContains⟩
  let exitEvent : Event SymbolicByte := ⟨.program ⟨thread,8+2*n,0,0⟩,.threadExit⟩
  let endEvent : Event SymbolicByte := ⟨.boundary geometry.launch,.boundary .kernelEnd⟩
  have hx := actual_exit_event profile e seedEvents n value map effects hshape hseed rf co sc
  have hf := actual_end_event profile e seedEvents n value map effects hshape hseed rf co sc
  have hp : (g).po (10+effects.length+n) (11+effects.length+n) := by
    refine ⟨⟨thread,7+2*n,0,0⟩,⟨thread,8+2*n,0,0⟩,?_,?_,rfl,
      Or.inl (by change 7+2*n<8+2*n; omega)⟩
    · simp [ExecutionGraph.programPoint,
        actual_store_event profile e seedEvents n value map effects hshape hseed rf co sc,
        polledStoreEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hx,Event.programPoint,EventOrigin.programPoint]
  have hfinish : (g).completionSW (11+effects.length+n) (12+effects.length+n) :=
    Or.inl ⟨exitEvent,endEvent,⟨thread,8+2*n,0,0⟩,geometry.launch,hx,hf,rfl,rfl,rfl,rfl,rfl⟩
  have hobserve : (g).completionSW (12+effects.length+n) id :=
    (g).boundary_observer_completion_sw _ id endEvent _ geometry.launch site.address
      hf rfl rfl he rfl ⟨_,rfl⟩
  have hord := (g).completion_cause_from_exit barriers byte (10+effects.length+n)
    (11+effects.length+n) (12+effects.length+n) id address site.address
    .generic .generic hstoreAddress hreadAddress ⟨_,hstore,rfl⟩ ⟨_,hread,rfl⟩ (by decide)
    hp hfinish hobserve
  exact (g).copy_aware_cause_subset_wgmma_cause barriers matching byte
    ((g).ordinary_cause_subset_copy_aware_cause barriers matching byte hord)

end APITailFacts
#print axioms output_to_any_observer

theorem checked_shared_access_physical (raw : BitVec 64) (payload : EncodedScalar)
    (access : MemoryAccess SymbolicByte) (byte : PhysicalByte) (written : SymbolicByte)
    (hm : MachineState.makeMemoryAccess memory thread .sharedCTA raw payload payload.size=.ok access)
    (hp : access.atPhysical memory.layout byte written) : byte.allocation=1 := by
  obtain ⟨address,hresolve,hspace,_⟩ :=
    MachineState.makeMemoryAccess_sound memory thread .sharedCTA raw payload payload.size access hm
  simp only [AddressModel.resolve,AddressModel.directTarget] at hresolve
  have hs : address.space=.shared thread.cta :=
    congrArg ByteAddress.space (Option.some.inj hresolve).symm
  have haccess : access.footprint.space=.shared thread.cta := hspace.trans hs
  obtain ⟨⟨space,offset⟩,hv,hl⟩ := hp
  have hc : access.footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hs : space=.shared thread.cta := hc.1.trans haccess
  subst space
  simp only [memory,PTX.Tests.TmaDataExecution.memory] at hl
  split at hl
  · cases hl
    rfl
  · cases hl

theorem effect_write_physical_shared (O : Oracle) (map : TensorMap2D) (query : Nat)
    (effects : List (Event SymbolicByte)) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (byte : PhysicalByte) (written : SymbolicByte)
    (hloop : afterArrive.tma2DElements geometry coord memory O spec map (-2) 0 0=.ok (query,effects))
    (hin : event ∈ effects) (hm : event.memory?=some operation) (hw : operation.write=some access)
    (hp : access.atPhysical memory.layout byte written) : byte.allocation=1 := by
  obtain ⟨element,payload,_,_,hform⟩ :=
    MachineState.tma2DElements_memory_form afterArrive geometry coord memory O spec map
      (-2) 0 0 query effects event operation hloop hin hm
  rcases hform with ⟨raw,other,_,rfl⟩ | ⟨other,hmake,rfl⟩
  · cases hw
  · cases hw
    exact checked_shared_access_physical (map.sharedByte 0 element) payload _ byte written hmake hp

section UntouchedDescriptor
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile))
  (seedEvents : List (Event SymbolicByte)) (n : Nat) (value : BitVec 64)
  (map : TensorMap2D) (effects : List (Event SymbolicByte))
  (hshape : e.execution.events=UnknownMap.rawEvents seedEvents n value)
  (hseed : seedEvents=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (O : Oracle) (query : Nat)
  (hloop : afterArrive.tma2DElements geometry coord memory O spec map (-2) 0 0=.ok (query,effects))
local notation "g" => e.toGraph rf co sc
include hshape hseed hloop

theorem actual_write_allocation (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes id byte written) :
    byte.allocation=1 ∨ byte.allocation=2 := by
  obtain ⟨operation,hm,access,hw,hphysical⟩ := hw
  change (g).memory? id=some operation at hm
  change access.atPhysical memory.layout byte written at hphysical
  obtain ⟨event,he,hop⟩ : ∃ event,(g).event? id=some event ∧ event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases actual_memory_event_form profile e seedEvents n value map effects hshape hseed rf co sc
      id event operation he hop with rfl | hin | rfl | rfl | ⟨site,hs,rfl⟩
  · cases hop
    cases hw
  · exact Or.inl (effect_write_physical_shared O map query effects event operation access byte written
      hloop hin hop hw hphysical)
  · cases hop
    cases hw
  · cases hop
    cases hw
    exact Or.inr (output_physical_bounds value byte written hphysical).1
  · cases hop
    cases hw

theorem no_descriptor_write (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation=0) : ¬ (g).toByteGraph.writes id byte written := by
  intro hw
  rcases actual_write_allocation profile e seedEvents n value map effects hshape hseed rf co sc O query hloop
    id byte written hw with ha | ha <;> omega

end UntouchedDescriptor
#print axioms actual_write_allocation
#print axioms no_descriptor_write

section DescriptorValue
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile))
  (seedEvents : List (Event SymbolicByte)) (n : Nat) (value : BitVec 64)
  (map : TensorMap2D) (effects : List (Event SymbolicByte))
  (hshape : e.execution.events=UnknownMap.rawEvents seedEvents n value)
  (hseed : seedEvents=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (O : Oracle) (query : Nat)
  (hloop : afterArrive.tma2DElements geometry coord memory O spec map (-2) 0 0=.ok (query,effects))
local notation "g" => e.toGraph rf co sc
include hshape hseed

theorem descriptor_byte_read (i : Fin 128) :
    (g).toByteGraph.reads 6 ⟨0,i.val⟩ (.tensorMapFragment map i) := by
  have hi := i.isLt
  have hmod : (256+i.val)%18446744073709551616=256+i.val := Nat.mod_eq_of_lt (by omega)
  have hsmall : ¬256+i.val<8 := by omega
  have hvalid : 256 ≤ 256+i.val ∧ 256+i.val<384 := by omega
  have hl : memory.layout ((mapDescriptorAccess map).footprint.byteAt i)=some ⟨0,i.val⟩ := by
    simp [mapDescriptorAccess,descriptorAccess,Footprint.byteAt,memory,PTX.Tests.TmaDataExecution.memory,
      BitVec.toNat_ofNat,hmod,hsmall,hvalid]
  refine ⟨⟨.gpuThread thread,.load,⟨.weak,none,.tensormap⟩,some (mapDescriptorAccess map),none⟩,?_,
    mapDescriptorAccess map,rfl,(mapDescriptorAccess map).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (mapDescriptorAccess map) i,hl⟩
  change ((g).event? 6).bind Event.memory?=_
  rw [actual_descriptor_event profile e seedEvents n value map effects hshape hseed rf co sc]
  rfl

include hloop
theorem descriptor_untainted (barriers : BarrierMatching) (matching : MBarrierMatching)
    (id : Nat) (byte : PhysicalByte) (hb : byte.allocation=0) :
    ¬ (g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers matching) id byte := by
  rintro (⟨write,written,hw,_⟩ | ⟨first,last,a,b,hw,_⟩)
  · exact no_descriptor_write profile e seedEvents n value map effects hshape hseed rf co sc O query hloop
      write byte written hb hw
  · exact no_descriptor_write profile e seedEvents n value map effects hshape hseed rf co sc O query hloop
      first byte a hb hw

theorem descriptor_map_from_enabled_memory (barriers : BarrierMatching) (matching : MBarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers matching)) :
    map=tile := by
  let i : Fin 128 := ⟨0,by decide⟩
  have hread := descriptor_byte_read profile e seedEvents n value map effects hshape hseed rf co sc i
  have hval := ByteGraph.observer_value_of_no_write (g).toByteGraph (g).po
    ((g).wgmmaAwareCause barriers matching) laws.sources laws.values 6 ⟨0,0⟩
    (.tensorMapFragment map i) hread
    (descriptor_untainted profile e seedEvents n value map effects hshape hseed rf co sc O query hloop
      barriers matching 6 ⟨0,0⟩ rfl)
    (fun write written => no_descriptor_write profile e seedEvents n value map effects hshape hseed
      rf co sc O query hloop write ⟨0,0⟩ written rfl)
  have hinit : (g).toByteGraph.initial ⟨0,0⟩=.tensorMapFragment tile i := rfl
  rw [hinit] at hval
  exact (SymbolicByte.tensorMapFragment.inj hval).1

end DescriptorValue
#print axioms descriptor_map_from_enabled_memory

end PTX.Tests.TmaConsumer.UnknownGraph

namespace PTX.Tests.TmaConsumer.MetadataBootstrap
open PTX.Model PTX.Tests.TmaDataExecution PTX.Tests.TmaConsumer PTX.Tests.TmaConsumer.UnknownGraph

def WordOperation (operation : MemoryOperation SymbolicByte) : Prop :=
  operation.wellFormed ∧ ∀ access,
    (operation.read=some access ∨ operation.write=some access) →
      access.footprint.size=8 ∧ access.footprint.base.toNat%8=0

def descriptorOperation (map : TensorMap2D) : MemoryOperation SymbolicByte :=
  ⟨.gpuThread thread,.load,⟨.weak,none,.tensormap⟩,some (mapDescriptorAccess map),none⟩
def observerOperation (site : GlobalObservationSite) (value : SymbolicByte) : MemoryOperation SymbolicByte :=
  ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
    some ⟨singletonFootprint site.address,fun _ => value⟩,none⟩

theorem load_word (value : BitVec 64) :
    WordOperation ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (readAccess value),none⟩ := by
  constructor
  · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  · intro access ha
    rcases ha with ha | ha
    · cases ha
      exact ⟨rfl,rfl⟩
    · cases ha

theorem store_word (value : BitVec 64) :
    WordOperation ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (outputAccess value)⟩ := by
  constructor
  · simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
  · intro access ha
    rcases ha with ha | ha
    · cases ha
    · cases ha
      exact ⟨rfl,rfl⟩

theorem data_word (O : Oracle) (map : TensorMap2D) (query : Nat)
    (effects : List (Event SymbolicByte)) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte)
    (hloop : afterArrive.tma2DElements geometry coord memory O spec map (-2) 0 0=.ok (query,effects))
    (hwidth : map.element.bytes=8) (hin : event ∈ effects) (hm : event.memory?=some operation) :
    WordOperation operation := by
  refine ⟨MachineState.tma2DElements_memory_wellFormed afterArrive geometry coord memory O spec map
    (-2) 0 0 query effects event operation hloop hin hm,?_⟩
  intro access ha
  have hs := MachineState.tma2DElements_access_shape afterArrive geometry coord memory O spec map
    (-2) 0 0 query effects event operation access hloop hin hm ha
  simpa [hwidth] using hs

theorem descriptor_physical_allocation (map : TensorMap2D) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (mapDescriptorAccess map).atPhysical memory.layout byte value) : byte.allocation=0 := by
  obtain ⟨⟨space,offset⟩,hv,hl⟩ := h
  have hc : (mapDescriptorAccess map).footprint.contains ⟨space,offset⟩ := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hv
  have hs : space=.global 0 := hc.1
  have hb : 256 ≤ offset.toNat ∧ offset.toNat<384 := hc.2
  have hsmall : ¬offset.toNat<8 := by omega
  subst space
  have heq : byte=⟨0,offset.toNat-256⟩ := by
    simpa [memory,PTX.Tests.TmaDataExecution.memory,hsmall,hb] using hl.symm
  subst byte
  rfl

section ActualOperations
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile))
  (seedEvents : List (Event SymbolicByte)) (n : Nat) (value : BitVec 64)
  (map : TensorMap2D) (effects : List (Event SymbolicByte))
  (hshape : e.execution.events=UnknownMap.rawEvents seedEvents n value)
  (hseed : seedEvents=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (O : Oracle) (query : Nat)
  (hloop : afterArrive.tma2DElements geometry coord memory O spec map (-2) 0 0=.ok (query,effects))
  (hwidth : map.element.bytes=8)
local notation "g" => e.toGraph rf co sc
include hshape hseed hloop hwidth

theorem actual_operation_cases (id : Nat) (operation : MemoryOperation SymbolicByte)
    (hm : (g).memory? id=some operation) :
    operation=descriptorOperation map ∨ WordOperation operation ∨
      (∃ site ∈ e.domain.sites,
        (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)) ∧
        operation=observerOperation site (e.observed site.physical)) := by
  obtain ⟨event,he,hop⟩ : ∃ event,(g).event? id=some event ∧ event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases actual_memory_event_form profile e seedEvents n value map effects hshape hseed rf co sc
    id event operation he hop with rfl | hin | rfl | rfl | ⟨site,hs,rfl⟩
  · cases hop
    exact Or.inl rfl
  · exact Or.inr (Or.inl (data_word O map query effects event operation hloop hwidth hin hop))
  · cases hop
    exact Or.inr (Or.inl (load_word value))
  · cases hop
    exact Or.inr (Or.inl (store_word value))
  · cases hop
    exact Or.inr (Or.inr ⟨site,hs,he,rfl⟩)

omit hwidth in
theorem global_write_event (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation=2) (hw : (g).toByteGraph.writes id byte written) :
    (g).event? id=some (polledStoreEvent (7+2*n) value) := by
  obtain ⟨operation,hm,access,hw,hphysical⟩ := hw
  change (g).memory? id=some operation at hm
  change access.atPhysical memory.layout byte written at hphysical
  obtain ⟨event,he,hop⟩ : ∃ event,(g).event? id=some event ∧ event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  rcases actual_memory_event_form profile e seedEvents n value map effects hshape hseed rf co sc
    id event operation he hop with rfl | hin | rfl | rfl | ⟨site,hs,rfl⟩
  · cases hop
    cases hw
  · have ha := effect_write_physical_shared O map query effects event operation access byte written
      hloop hin hop hw hphysical
    omega
  · cases hop
    cases hw
  · exact he
  · cases hop
    cases hw

omit hwidth in
theorem global_write_id (unique : (g).uniqueProgramPoints) (id : Nat)
    (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation=2) (hw : (g).toByteGraph.writes id byte written) :
    id=10+effects.length+n := by
  have he := global_write_event profile e seedEvents n value map effects hshape hseed rf co sc O query hloop
    id byte written hb hw
  have hpoint : (g).programPoint id=some ⟨thread,7+2*n,0,0⟩ := by
    simp [ExecutionGraph.programPoint,he,polledStoreEvent,Event.programPoint,EventOrigin.programPoint]
  have hex := actual_store_event profile e seedEvents n value map effects hshape hseed rf co sc
  have hexpoint : (g).programPoint (10+effects.length+n)=some ⟨thread,7+2*n,0,0⟩ := by
    simp [ExecutionGraph.programPoint,hex,polledStoreEvent,Event.programPoint,EventOrigin.programPoint]
  exact unique id (10+effects.length+n) ⟨thread,7+2*n,0,0⟩ hpoint hexpoint

end ActualOperations
#print axioms actual_operation_cases
#print axioms global_write_id
section NoRaceIncidents
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile))
  (seedEvents : List (Event SymbolicByte)) (n : Nat) (value : BitVec 64)
  (map : TensorMap2D) (effects : List (Event SymbolicByte))
  (hshape : e.execution.events=UnknownMap.rawEvents seedEvents n value)
  (hseed : seedEvents=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (O : Oracle) (query : Nat)
  (hloop : afterArrive.tma2DElements geometry coord memory O spec map (-2) 0 0=.ok (query,effects))
local notation "g" => e.toGraph rf co sc
include hshape hseed hloop

theorem descriptor_not_racing (barriers : BarrierMatching) (matching : MBarrierMatching) (id : Nat)
    (hm : (g).memory? id=some (descriptorOperation map)) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) id other ∧
      ¬(g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) other id := by
  apply ByteGraph.readonly_no_race_of_unwritten_reads
  · intro byte written hw
    obtain ⟨operation,hop,access,hw,_⟩ := hw
    have he := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hw
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hr,hphysical⟩ := hr
    have he := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hr
    have hb := descriptor_physical_allocation map byte readValue hphysical
    exact no_descriptor_write profile e seedEvents n value map effects hshape hseed rf co sc O query hloop
      write byte written hb hw

theorem observer_not_racing (unique : (g).uniqueProgramPoints)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (id : Nat)
    (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical))) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) id other ∧
      ¬(g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) other id := by
  have hm : (g).memory? id=some (observerOperation site (e.observed site.physical)) := by
    simp [ExecutionGraph.memory?,he,observerEvent,observerOperation,Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte written hw
    obtain ⟨operation,hop,access,hw,_⟩ := hw
    have heq := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hw
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hr,hphysical⟩ := hr
    have heq := Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hr
    have hresolved : memory.layout site.address=some site.physical := by
      simpa [kernel] using e.domain.resolved site hs
    have hphysical := observer_access_physical_unique memory.layout site (e.observed site.physical)
      byte readValue hresolved hphysical
    have hg := global_site_resolved_shape site (e.domain.global site hs) hresolved
    have hglobal : byte.allocation=0 ∨ byte.allocation=2 := by
      rw [hphysical.1]
      rcases hg.2 with ⟨_,hp⟩ | ⟨_,_,hp⟩
      · rw [hp]
        exact Or.inr rfl
      · rw [hp]
        exact Or.inl rfl
    have hwrite := actual_write_allocation profile e seedEvents n value map effects hshape hseed
      rf co sc O query hloop write byte written hw
    have hout : byte.allocation=2 := by
      rcases hglobal with hg | hg <;> rcases hwrite with hw | hw <;> omega
    have hid := global_write_id profile e seedEvents n value map effects hshape hseed
      rf co sc O query hloop unique write byte written hout hw
    subst write
    have houtPhysical : (outputAccess value).atPhysical memory.layout byte written := by
      obtain ⟨writeOp,hop,writeAccess,hwrite,hphysical⟩ := hw
      have hstore : (g).memory? (10+effects.length+n)=some
          ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some (outputAccess value)⟩ := by
        simp [ExecutionGraph.memory?,
          actual_store_event profile e seedEvents n value map effects hshape hseed rf co sc,
          polledStoreEvent,Event.memory?]
      have heq := Option.some.inj (hop.symm.trans hstore)
      subst writeOp
      cases hwrite
      exact hphysical
    exact output_to_any_observer profile e seedEvents n value map effects hshape hseed rf co sc
      barriers matching id site hs he byte written houtPhysical hphysical.1

end NoRaceIncidents

section Bootstrap
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile))
  (seedEvents : List (Event SymbolicByte)) (n : Nat) (value : BitVec 64)
  (map : TensorMap2D) (effects : List (Event SymbolicByte))
  (hshape : e.execution.events=UnknownMap.rawEvents seedEvents n value)
  (hseed : seedEvents=afterArrive.events++tma2DEvents thread 3 barrierAddress map (mapDescriptorEvent map) effects)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (O : Oracle) (query : Nat)
  (hloop : afterArrive.tma2DElements geometry coord memory O spec map (-2) 0 0=.ok (query,effects))
  (hwidth : map.element.bytes=8)
local notation "g" => e.toGraph rf co sc
include hshape hseed hloop hwidth

theorem unknown_map_no_mixed_size_race (unique : (g).uniqueProgramPoints)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (g).toByteGraph.noMixedSizeRace (g).po ((g).wgmmaAwareCause barriers matching) := by
  intro x y hrace
  have hcopy := hrace
  obtain ⟨byte,hconflict,hforward,hbackward,hstrong⟩ := hcopy
  have hoverlap := hconflict.2.1
  obtain ⟨mx,ny,ax,ay,hm,hn,_,_,_⟩ := hoverlap
  rcases actual_operation_cases profile e seedEvents n value map effects hshape hseed rf co sc O query hloop hwidth
    x mx hm with hd | hx | ⟨site,hs,he,ho⟩
  · subst mx
    exact False.elim ((descriptor_not_racing profile e seedEvents n value map effects hshape hseed
      rf co sc O query hloop barriers matching x hm y).1 hrace)
  · rcases actual_operation_cases profile e seedEvents n value map effects hshape hseed rf co sc O query hloop hwidth
      y ny hn with hd | hy | ⟨site,hs,he,ho⟩
    · subst ny
      exact False.elim ((descriptor_not_racing profile e seedEvents n value map effects hshape hseed
        rf co sc O query hloop barriers matching y hn x).2 hrace)
    · exact ByteGraph.uniformSize_of_aligned_overlap (g).toByteGraph x y mx ny 8 hm hn hx.1 hy.1 hx.2 hy.2 hconflict.2.1
    · exact False.elim ((observer_not_racing profile e seedEvents n value map effects hshape hseed
        rf co sc O query hloop unique barriers matching y site hs he x).2 hrace)
  · exact False.elim ((observer_not_racing profile e seedEvents n value map effects hshape hseed
      rf co sc O query hloop unique barriers matching x site hs he y).1 hrace)

theorem map_from_common_memory (unique : (g).uniqueProgramPoints)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (laws : (g).toByteGraph.MemoryAxioms (g).po ((g).wgmmaAwareCause barriers matching)) :
    map=tile :=
  descriptor_map_from_enabled_memory profile e seedEvents n value map effects hshape hseed rf co sc O query hloop
    barriers matching (laws (unknown_map_no_mixed_size_race profile e seedEvents n value map effects hshape hseed
      rf co sc O query hloop hwidth unique barriers matching))

end Bootstrap
#print axioms unknown_map_no_mixed_size_race
#print axioms map_from_common_memory

theorem complete_constraints_no_mixed (profile : MachineProfile)
    (e : ObservedExecution (kernel profile)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (constraints : CandidateConstraints e w) :
    (w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e) := by
  obtain ⟨query,events,n,value,hstep,hshape⟩ :=
    UnknownMap.complete_candidate_events_without_map_assumption profile e.execution complete
  obtain ⟨map,effects,hmap,hwidth,hloop,hseed⟩ :=
    unknown_seed_tma_inventory (e.execution.oracle coord) query events hstep
  exact unknown_map_no_mixed_size_race profile e events n value map effects hshape hseed
    w.rf w.co w.sc (e.execution.oracle coord) query hloop hwidth constraints.programPoints
    w.barriers w.mbarriers

theorem complete_constraints_oracle_map (profile : MachineProfile)
    (e : ObservedExecution (kernel profile)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (constraints : CandidateConstraints e w) :
    e.execution.oracle coord 0=.tensorMap2D tile := by
  obtain ⟨query,events,n,value,hstep,hshape⟩ :=
    UnknownMap.complete_candidate_events_without_map_assumption profile e.execution complete
  obtain ⟨map,effects,hmap,hwidth,hloop,hseed⟩ :=
    unknown_seed_tma_inventory (e.execution.oracle coord) query events hstep
  have heq := map_from_common_memory profile e events n value map effects hshape hseed
    w.rf w.co w.sc (e.execution.oracle coord) query hloop hwidth constraints.programPoints
    w.barriers w.mbarriers constraints.memory
  rw [heq] at hmap
  cases ho : e.execution.oracle coord 0 with
  | tensorMap2D actualMap =>
    have heq : actualMap=tile := by
      simpa [MachineState.readTensorMap2D,Except.map,ho] using hmap
    subst actualMap
    rfl
  | scalar _ | bytes _ _ | permutation _ _ =>
    simp [MachineState.readTensorMap2D,Except.map,ho] at hmap

theorem complete_component_oracle_map (profile : MachineProfile)
    (e : ObservedExecution (kernel profile))
    (complete : e.execution.Complete) (consistent : ComponentConsistent e) :
    e.execution.oracle coord 0=.tensorMap2D tile := by
  obtain ⟨w,constraints⟩ := consistent
  exact complete_constraints_oracle_map profile e w complete constraints

theorem complete_component_polled_event_normal_form (profile : MachineProfile)
    (e : ObservedExecution (kernel profile))
    (complete : e.execution.Complete) (consistent : ComponentConsistent e) :
    ∃ n value,e.execution.events=polledRawEvents n value :=
  complete_candidate_event_normal_form profile e.execution
    (complete_component_oracle_map profile e complete consistent) complete

#print axioms complete_constraints_no_mixed
#print axioms complete_component_oracle_map
#print axioms complete_component_polled_event_normal_form

end PTX.Tests.TmaConsumer.MetadataBootstrap

namespace PTX.Tests.TmaConsumer.AnyHistory
open PTX.Model PTX.Tests.TmaDataExecution PTX.Tests.TmaConsumer
open PTX.Tests.TmaConsumer.ArbitraryMatching

def seen (history : List Nat) (id index : Nat) : Bool :=
  decide (id ∈ history.take index)

private theorem take_next (history : List Nat) (index id : Nat)
    (hp : history[index]?=some id) :
    history.take (index+1)=history.take index++[id] := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hp
  rw [List.take_succ_eq_append_getElem hi,he]

private theorem unseen_before (history : List Nat) (unique : history.Nodup)
    (index id : Nat) (hp : history[index]?=some id) :
    id ∉ history.take index := by
  intro hm
  obtain ⟨j,hj,hget⟩ := List.mem_take_iff_getElem.mp hm
  have hjlen : j< history.length := by omega
  have hget' : history[j]?=some id := by
    rw [List.getElem?_eq_getElem hjlen,hget]
  have heq := unique.eq_of_getElem?_eq hjlen (hget'.trans hp.symm)
  omega

private theorem seen_next (history : List Nat) (index id wanted : Nat)
    (hp : history[index]?=some id) :
    seen history wanted (index+1)=(seen history wanted index || decide (id=wanted)) := by
  unfold seen
  rw [take_next history index id hp]
  simp [List.mem_append,eq_comm]

theorem arrive_any_phase (phase : Nat) (completed : Bool) :
    (phaseLife false completed).apply phase (.update (.arrive 1 false 16 false) none)=
      .ok (phaseLife true completed) := by
  cases completed <;> rfl

theorem complete_any_phase (phase : Nat) (arrived : Bool) :
    (phaseLife arrived false).apply phase (.update (.completeTx 16) none)=
      .ok (phaseLife arrived true) := by
  cases arrived <;> rfl

section History
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (m : MBarrierMatching)
local notation "g" => pollingGraph profile n value values rf co sc
variable (rules : (pollingGraph profile n value values rf co sc).MBarrierProtocol m)
include rules

theorem entry_object (object : PhysicalByte) (index id : Nat)
    (hp : ExecutionGraph.mbarrierPosition m object index id) : object=barrierObject := by
  obtain ⟨record,hr,hl,_⟩ := rules.entries object index id hp
  rcases polling_all_mbarrier_cases profile n value values rf co sc id record hr with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    have h : some barrierObject=some object := hl
    exact Option.some.inj h.symm

theorem history_nonempty : 0<(m.history barrierObject).length := by
  obtain ⟨object,index,hl,hp⟩ := rules.covers 2 initRecord
    (polling_init_mbarrier profile n value values rf co sc)
  have ho := entry_object profile n value values rf co sc m rules object index 2 hp
  subst object
  have hi := (List.getElem?_eq_some_iff.mp hp).1
  omega

theorem history_first_init :
    ExecutionGraph.mbarrierPosition m barrierObject 0 2 := by
  have hlen := history_nonempty profile n value values rf co sc m rules
  let id := (m.history barrierObject)[0]'hlen
  have hp : ExecutionGraph.mbarrierPosition m barrierObject 0 id := by
    simp [ExecutionGraph.mbarrierPosition,id,hlen]
  obtain ⟨record,hr,_,_⟩ := rules.entries barrierObject 0 id hp
  have ht := rules.transition barrierObject 0 id record hp hr
  rcases polling_all_mbarrier_cases profile n value values rf co sc id record hr with
    ⟨hid,hrec⟩ | ⟨hid,hrec⟩ | ⟨hid,hrec⟩ | ⟨i,hi,hid,hrec⟩ | ⟨hid,hrec⟩
  · rw [hid] at hp
    exact hp
  all_goals rw [rules.initial barrierObject,hrec] at ht
  all_goals simp [MBarrierLife.apply,MBarrierLife.initial,arrival,completion,failedWaitRecord,
    waiting,success,waitRecord,throw,throwThe,bind,Except.bind] at ht

theorem history_state_one :
    m.state barrierObject 1=phaseLife false false := by
  have hp := history_first_init profile n value values rf co sc m rules
  have ht := rules.transition barrierObject 0 2 initRecord hp
    (polling_init_mbarrier profile n value values rf co sc)
  rw [rules.initial barrierObject] at ht
  have he : MBarrierLife.initial.apply (m.selectedPhase 2) initRecord.operation=
      .ok (phaseLife false false) := rfl
  rw [he] at ht
  exact Except.ok.inj ht.symm

end History
#print axioms history_first_init
#print axioms history_state_one
section Summary
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (m : MBarrierMatching)
  (rules : (pollingGraph profile n value values rf co sc).MBarrierProtocol m)
include rules

theorem history_state_summary (k : Nat) (bound : k+1 ≤ (m.history barrierObject).length) :
    m.state barrierObject (k+1)=
      phaseLife (seen (m.history barrierObject) 3 (k+1)) (seen (m.history barrierObject) 9 (k+1)) := by
  induction k with
  | zero =>
    have hfirst := history_first_init profile n value values rf co sc m rules
    have ht : (m.history barrierObject).take 1=[2] := by
      simpa using take_next (m.history barrierObject) 0 2 hfirst
    rw [history_state_one profile n value values rf co sc m rules]
    simp [seen,ht]
  | succ k ih =>
    let index := k+1
    have hi : index<(m.history barrierObject).length := by omega
    let id := (m.history barrierObject)[index]'hi
    have hp : ExecutionGraph.mbarrierPosition m barrierObject index id := by
      simp [ExecutionGraph.mbarrierPosition,id,hi]
    obtain ⟨record,hr,_,_⟩ := rules.entries barrierObject index id hp
    have ht := rules.transition barrierObject index id record hp hr
    have hprev := ih (by omega)
    change m.state barrierObject index=phaseLife
      (seen (m.history barrierObject) 3 index) (seen (m.history barrierObject) 9 index) at hprev
    rw [hprev] at ht
    change m.state barrierObject (index+1)=phaseLife
      (seen (m.history barrierObject) 3 (index+1)) (seen (m.history barrierObject) 9 (index+1))
    rcases polling_all_mbarrier_cases profile n value values rf co sc id record hr with
      ⟨hid,hrec⟩ | ⟨hid,hrec⟩ | ⟨hid,hrec⟩ | ⟨j,hj,hid,hrec⟩ | ⟨hid,hrec⟩
    all_goals rw [hid,hrec] at ht
    all_goals rw [hid] at hp
    · have hf := history_first_init profile n value values rf co sc m rules
      have heq := (rules.uniqueHistory barrierObject).eq_of_getElem?_eq
        (history_nonempty profile n value values rf co sc m rules) (hf.trans hp.symm)
      omega
    · have hbefore := unseen_before (m.history barrierObject) (rules.uniqueHistory barrierObject) index 3 hp
      have hs : seen (m.history barrierObject) 3 index=false := by simp [seen,hbefore]
      rw [hs] at ht
      change (phaseLife false (seen (m.history barrierObject) 9 index)).apply (m.selectedPhase 3)
        (.update (.arrive 1 false 16 false) none)=.ok (m.state barrierObject (index+1)) at ht
      rw [arrive_any_phase] at ht
      have he := Except.ok.inj ht.symm
      rw [he,seen_next (m.history barrierObject) index 3 3 hp,
        seen_next (m.history barrierObject) index 3 9 hp]
      simp [hs]
    · have hbefore := unseen_before (m.history barrierObject) (rules.uniqueHistory barrierObject) index 9 hp
      have hs : seen (m.history barrierObject) 9 index=false := by simp [seen,hbefore]
      rw [hs] at ht
      change (phaseLife (seen (m.history barrierObject) 3 index) false).apply (m.selectedPhase 9)
        (.update (.completeTx 16) none)=.ok (m.state barrierObject (index+1)) at ht
      rw [complete_any_phase] at ht
      have he := Except.ok.inj ht.symm
      rw [he,seen_next (m.history barrierObject) index 9 3 hp,
        seen_next (m.history barrierObject) index 9 9 hp]
      simp [hs]
    · obtain ⟨_,_,_,he⟩ := MBarrierLife.apply_wait_state
        (phaseLife (seen (m.history barrierObject) 3 index) (seen (m.history barrierObject) 9 index))
        (m.state barrierObject (index+1)) (m.selectedPhase (10+j))
        ⟨.primary,.parity 0,false,none⟩ ht
      rw [he,seen_next (m.history barrierObject) index (10+j) 3 hp,
        seen_next (m.history barrierObject) index (10+j) 9 hp]
      have h3 : 10+j≠3 := by omega
      have h9 : 10+j≠9 := by omega
      simp [h3,h9]
    · obtain ⟨_,_,_,he⟩ := MBarrierLife.apply_wait_state
        (phaseLife (seen (m.history barrierObject) 3 index) (seen (m.history barrierObject) 9 index))
        (m.state barrierObject (index+1)) (m.selectedPhase (10+n))
        ⟨.primary,.parity 0,true,none⟩ ht
      rw [he,seen_next (m.history barrierObject) index (10+n) 3 hp,
        seen_next (m.history barrierObject) index (10+n) 9 hp]
      have h3 : 10+n≠3 := by omega
      have h9 : 10+n≠9 := by omega
      simp [h3,h9]

end Summary
#print axioms history_state_summary

private theorem seen_position (history : List Nat) (id index : Nat) (h : seen history id index=true) :
    ∃ j,j< index ∧ history[j]?=some id := by
  have hm : id ∈ history.take index := of_decide_eq_true h
  obtain ⟨j,hj,hget⟩ := List.mem_take_iff_getElem.mp hm
  have hjlen : j< history.length := by omega
  refine ⟨j,by omega,?_⟩
  rw [List.getElem?_eq_getElem hjlen,hget]

section Completion
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (m : MBarrierMatching)
  (rules : (pollingGraph profile n value values rf co sc).MBarrierProtocol m)
local notation "g" => pollingGraph profile n value values rf co sc
include rules

theorem noninit_index_positive (index id : Nat)
    (hp : ExecutionGraph.mbarrierPosition m barrierObject index id) (hne : id≠2) : 0< index := by
  have hf := history_first_init profile n value values rf co sc m rules
  by_contra hn
  have hi : index=0 := by omega
  subst index
  have heq : id=2 := Option.some.inj (hp.symm.trans hf)
  exact hne heq

theorem state_at_position (index id : Nat)
    (hp : ExecutionGraph.mbarrierPosition m barrierObject index id) (hne : id≠2) :
    m.state barrierObject index=
      phaseLife (seen (m.history barrierObject) 3 index) (seen (m.history barrierObject) 9 index) := by
  have hpos := noninit_index_positive profile n value values rf co sc m rules index id hp hne
  have hbound := (List.getElem?_eq_some_iff.mp hp).1
  have heq : index-1+1=index := by omega
  have hstate := history_state_summary profile n value values rf co sc m rules (index-1) (by omega)
  simpa only [heq] using hstate

theorem true_wait_history_facts :
    ∃ wi,ExecutionGraph.mbarrierPosition m barrierObject wi (10+n) ∧
      m.selectedPhase (10+n)=0 ∧
      seen (m.history barrierObject) 3 wi=true ∧ seen (m.history barrierObject) 9 wi=true ∧
      m.state barrierObject wi=phaseLife true true := by
  obtain ⟨object,wi,_,hp⟩ := rules.covers (10+n) waiting
    (polling_true_mbarrier profile n value values rf co sc)
  have ho := entry_object profile n value values rf co sc m rules object wi (10+n) hp
  subst object
  have hstate := state_at_position profile n value values rf co sc m rules wi (10+n) hp (by omega)
  have ht := rules.transition barrierObject wi (10+n) waiting hp
    (polling_true_mbarrier profile n value values rf co sc)
  rw [hstate] at ht
  change (phaseLife (seen (m.history barrierObject) 3 wi) (seen (m.history barrierObject) 9 wi)).apply
    (m.selectedPhase (10+n)) (waitOperation true)=.ok (m.state barrierObject (wi+1)) at ht
  have hphase := (phase_wait_necessary _ _ true _ _ ht).1
  have hflags := phase_true_wait_requires_both_updates _ _ _ _ ht
  refine ⟨wi,hp,hphase,hflags.1,hflags.2,?_⟩
  simpa only [hflags.1,hflags.2] using hstate

theorem history_wait_observes : (g).observesBulkCompletion m 4 (10+n) := by
  obtain ⟨wi,hw,hsel,ha,hc,hstateW⟩ := true_wait_history_facts profile n value values rf co sc m rules
  obtain ⟨ci,hlt,hc⟩ := seen_position (m.history barrierObject) 9 wi hc
  have hstateC := state_at_position profile n value values rf co sc m rules ci 9 hc (by decide)
  have hn := unseen_before (m.history barrierObject) (rules.uniqueHistory barrierObject) ci 9 hc
  have hseen : seen (m.history barrierObject) 9 ci=false := by simp [seen,hn]
  rw [hseen] at hstateC
  cases hflag : seen (m.history barrierObject) 3 ci
  · have hstateC' : m.state barrierObject ci=phaseLife false false := by simpa [hflag] using hstateC
    refine ⟨9,barrierObject,ci,wi,completion,waiting,success,
      ⟨.v0,0,0,1,1,0,false,0⟩,
      polling_own_complete_tx profile n value values rf co sc,hc,hw,hlt,
      polling_complete_mbarrier profile n value values rf co sc,
      polling_true_mbarrier profile n value values rf co sc,rfl,rfl,?_,?_,Or.inl ⟨rfl,hsel⟩⟩
    · rw [hstateC']
      rfl
    · rw [hstateC',hstateW]
      rfl
  · have hstateC' : m.state barrierObject ci=phaseLife true false := by simpa [hflag] using hstateC
    refine ⟨9,barrierObject,ci,wi,completion,waiting,success,
      ⟨.v0,0,0,1,0,16,false,0⟩,
      polling_own_complete_tx profile n value values rf co sc,hc,hw,hlt,
      polling_complete_mbarrier profile n value values rf co sc,
      polling_true_mbarrier profile n value values rf co sc,rfl,rfl,?_,?_,Or.inl ⟨rfl,hsel⟩⟩
    · rw [hstateC']
      rfl
    · rw [hstateC',hstateW]
      rfl

end Completion
#print axioms true_wait_history_facts
#print axioms history_wait_observes


section Visibility
variable (profile : MachineProfile) (n : Nat) (value : BitVec 64)
  (values : PhysicalByte → SymbolicByte)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (m : MBarrierMatching)
  (rules : (pollingGraph profile n value values rf co sc).MBarrierProtocol m)
local notation "pg" => pollingGraph profile n value values rf co sc
include rules

theorem zero0_acquired_for_any_matching :
    (pg).bulkAcquiringCompletion m 7 (10+n) := by
  have hi := polling_data_issue profile n value values rf co sc
  have he : (pg).event? 7 = some ((zeroData 3)[0]'(by decide)) := by
    rw [polling_common_prefix profile n value values rf co sc 7 (by decide)]
    rfl
  refine ⟨4,waiting,
    ⟨⟨thread,3,0,0⟩,dataIssue,(zeroData 3)[0]'(by decide),hi,he,rfl⟩,?_,
    history_wait_observes profile n value values rf co sc m rules,
    ⟨9,polling_own_complete_tx profile n value values rf co sc,
      polling_completion_in_scope profile n value values rf co sc⟩,
    polling_true_mbarrier profile n value values rf co sc,rfl⟩
  simp [ExecutionGraph.memory?,he,zeroData,Event.memory?]

theorem zero0_to_load_for_any_matching (barriers : BarrierMatching) (i : Fin 8) :
    (pg).wgmmaAwareCause barriers m ⟨1,i.val⟩ 7 (11+n) := by
  let address := zero0.footprint.byteAt i
  have hwrite : (pg).memory? 7 =
      some ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero0⟩ := by
    unfold ExecutionGraph.memory?
    rw [polling_common_prefix profile n value values rf co sc 7 (by decide)]
    rfl
  have hread : (pg).memory? (11+n) =
      some ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (readAccess value),none⟩ := by
    simp [ExecutionGraph.memory?,polling_load_event profile n value values rf co sc,
      polledLoadEvent,Event.memory?]
  have hlayout := shared_zero_byte_resolves i
  have hx : (pg).accessesAddress 7 address ⟨1,i.val⟩ :=
    ⟨hlayout,_,zero0,hwrite,Or.inr rfl,zero0.footprint.at_mem i⟩
  have hy : (pg).accessesAddress (11+n) address ⟨1,i.val⟩ :=
    ⟨hlayout,_,readAccess value,hread,Or.inl rfl,zero0.footprint.at_mem i⟩
  have hb : (pg).bulkCompletionCause m
      ((pg).wgmmaAwareBaseCausality barriers m) ⟨1,i.val⟩ 7 (11+n) :=
    ⟨10+n,address,address,zero0_acquired_for_any_matching profile n value values rf co sc m rules,hx,hy,
      ⟨_,hwrite,rfl⟩,Or.inl ⟨_,hread,rfl⟩,
      Or.inl ⟨rfl,(pg).po_into_wgmma_base barriers m
        (polling_wait_before_load profile n value values rf co sc)⟩⟩
  exact Or.inl (Or.inr (Or.inl hb))
end Visibility
#print axioms zero0_to_load_for_any_matching

end PTX.Tests.TmaConsumer.AnyHistory

namespace PTX.Tests.TmaConsumer.ObservedMatching
open PTX.Model PTX.Tests.TmaDataExecution PTX.Tests.TmaConsumer

section Views
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile)) (n : Nat) (value : BitVec 64)
  (hshape : e.execution.events=polledRawEvents n value)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "a" => e.toGraph rf co sc
local notation "r" => pollingGraph profile n value e.observed rf co sc
include hshape

theorem observed_events : e.events=pollingPrefix n value++e.observerEvents := by
  change ([⟨.boundary geometry.launch,.boundary .kernelStart⟩]++e.execution.events++
    [⟨.boundary geometry.launch,.boundary .kernelEnd⟩]++e.observerEvents)=_
  rw [hshape]
  rfl

theorem prefix_event (id : Nat) (hi : id<15+n) :
    (a).event? id=(pollingPrefix n value)[id]? := by
  change e.events[id]?=_
  rw [observed_events profile e n value hshape]
  apply List.getElem?_append_left
  rw [polling_prefix_length]
  exact hi

theorem suffix_observer (id : Nat) (event : Event SymbolicByte) (hi : 15+n ≤ id)
    (he : (a).event? id=some event) :
    ∃ site ∈ e.domain.sites,event=observerEvent geometry.launch site (e.observed site.physical) := by
  change e.events[id]?=some event at he
  rw [observed_events profile e n value hshape,
    List.getElem?_append_right (by rw [polling_prefix_length]; exact hi)] at he
  change e.observerEvents[id-(pollingPrefix n value).length]?=some event at he
  obtain ⟨site,hs,heq⟩ := List.mem_map.mp (List.mem_of_getElem? he)
  exact ⟨site,hs,heq.symm⟩

theorem suffix_point_none (id : Nat) (hi : 15+n ≤ id) : (a).programPoint id=none := by
  unfold ExecutionGraph.programPoint
  cases he : (a).event? id with
  | none => rfl
  | some event =>
    obtain ⟨site,_,rfl⟩ := suffix_observer profile e n value hshape rf co sc id event hi he
    rfl

theorem suffix_mbarrier_none (id : Nat) (hi : 15+n ≤ id) : (a).mbarrier? id=none := by
  unfold ExecutionGraph.mbarrier?
  cases he : (a).event? id with
  | none => rfl
  | some event =>
    obtain ⟨site,_,rfl⟩ := suffix_observer profile e n value hshape rf co sc id event hi he
    rfl

theorem program_point_view : (a).programPoint=(r).programPoint := by
  funext id
  by_cases hi : id<15+n
  · unfold ExecutionGraph.programPoint
    rw [prefix_event profile e n value hshape rf co sc id hi,
      polling_prefix_event profile n value e.observed rf co sc id hi]
  · have hleft := suffix_point_none profile e n value hshape rf co sc id (by omega)
    have hright := suffix_point_none profile (pollingObservedExecution profile n value e.observed) n value
      (polling_execution_events profile n value) rf co sc id (by omega)
    exact hleft.trans hright.symm

theorem mbarrier_view : (a).mbarrier?=(r).mbarrier? := by
  funext id
  by_cases hi : id<15+n
  · unfold ExecutionGraph.mbarrier?
    rw [prefix_event profile e n value hshape rf co sc id hi,
      polling_prefix_event profile n value e.observed rf co sc id hi]
  · have hleft := suffix_mbarrier_none profile e n value hshape rf co sc id (by omega)
    have hright := suffix_mbarrier_none profile (pollingObservedExecution profile n value e.observed) n value
      (polling_execution_events profile n value) rf co sc id (by omega)
    exact hleft.trans hright.symm

theorem po_view : (a).po=(r).po := by
  funext x y
  simp only [ExecutionGraph.po,program_point_view profile e n value hshape rf co sc]

end Views

section Protocol
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile)) (n : Nat) (value : BitVec 64)
  (hshape : e.execution.events=polledRawEvents n value)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
  (m : MBarrierMatching)
  (rules : (e.toGraph rf co sc).MBarrierProtocol m)
local notation "a" => e.toGraph rf co sc
local notation "r" => pollingGraph profile n value e.observed rf co sc
include hshape rules

theorem reference_protocol : (r).MBarrierProtocol m := by
  have hm := mbarrier_view profile e n value hshape rf co sc
  have hpo := po_view profile e n value hshape rf co sc
  constructor
  · exact rules.uniqueHistory
  · intro id record hr
    have ha : (a).mbarrier? id=some record := by rw [hm]; exact hr
    exact rules.covers id record ha
  · intro object index id hp
    obtain ⟨record,hr,hl,hv⟩ := rules.entries object index id hp
    exact ⟨record,by rwa [hm] at hr,hl,hv⟩
  · exact rules.initial
  · intro object index id record hp hr
    apply rules.transition object index id record hp
    rwa [hm]
  · intro object i j x y hx hy hp
    apply rules.programOrder object i j x y hx hy
    rwa [hpo]
  · intro object index id record wait token hp hr hop ht
    have ha : (a).mbarrier? id=some record := by rw [hm]; exact hr
    simpa only [hm] using rules.tokenOrigin object index id record wait token hp ha hop ht
  · intro object index id record count drop tx noComplete token state hp hr hop ha hgt
    have hr' : (a).mbarrier? id=some record := by rw [hm]; exact hr
    simpa only [hm] using rules.primaryReuseWait object index id record count drop tx noComplete token state
      hp hr' hop ha hgt

end Protocol
#print axioms reference_protocol
section Visibility
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile)) (n : Nat) (value : BitVec 64)
  (hshape : e.execution.events=polledRawEvents n value)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "a" => e.toGraph rf co sc
local notation "r" => pollingGraph profile n value e.observed rf co sc
include hshape

theorem prefix_reference_event (id : Nat) (hi : id<15+n) : (a).event? id=(r).event? id := by
  rw [prefix_event profile e n value hshape rf co sc id hi,
    polling_prefix_event profile n value e.observed rf co sc id hi]

theorem actual_own_complete_tx : (a).bulkCompleteTxOf 4 9 := by
  have hi : (a).asyncIssue? 4=some (⟨thread,3,0,0⟩,dataIssue) := by
    unfold ExecutionGraph.asyncIssue?
    rw [prefix_event profile e n value hshape rf co sc 4 (by omega)]
    rfl
  have hc : (a).event? 9=some implicitCompleteEvent := by
    rw [prefix_event profile e n value hshape rf co sc 9 (by omega)]
    rfl
  refine ⟨⟨thread,3,0,0⟩,dataIssue,barrierAddress,16,completion,hi,rfl,
    ⟨⟨thread,3,0,0⟩,dataIssue,implicitCompleteEvent,hi,hc,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
  simp [ExecutionGraph.mbarrier?,hc,implicitCompleteEvent]

omit hshape in
theorem reference_complete_id (complete : Nat) (h : (r).bulkCompleteTxOf 4 complete) : complete=9 := by
  obtain ⟨_,_,_,bytes,control,_,_,_,hm,_,hop,_⟩ := h
  rcases polling_all_mbarrier_cases profile n value e.observed rf co sc complete control hm with
    ⟨hid,rfl⟩ | ⟨hid,rfl⟩ | ⟨hid,rfl⟩ | ⟨j,hj,hid,rfl⟩ | ⟨hid,rfl⟩
  · cases hop
  · cases hop
  · exact hid
  · cases hop
  · cases hop

theorem actual_wait_observes (m : MBarrierMatching) (rules : (a).MBarrierProtocol m) :
    (a).observesBulkCompletion m 4 (10+n) := by
  have hprotocol := reference_protocol profile e n value hshape rf co sc m rules
  obtain ⟨complete,object,ci,wi,control,waitingRecord,wait,state,
    hcopy,hc,hw,hlt,hcm,hwm,hop,hs,hactive,hepoch,hobserves⟩ :=
      AnyHistory.history_wait_observes profile n value e.observed rf co sc m hprotocol
  have hid := reference_complete_id profile e n value rf co sc complete hcopy
  subst complete
  have hm := mbarrier_view profile e n value hshape rf co sc
  refine ⟨9,object,ci,wi,control,waitingRecord,wait,state,
    actual_own_complete_tx profile e n value hshape rf co sc,hc,hw,hlt,?_,?_,hop,hs,hactive,hepoch,hobserves⟩
  · rwa [hm]
  · rwa [hm]

theorem actual_completion_scope : (a).strong 9 (10+n) := by
  have hc : (a).event? 9=some implicitCompleteEvent := by
    rw [prefix_event profile e n value hshape rf co sc 9 (by omega)]
    rfl
  have hw : (a).event? (10+n)=some (controlEvent (4+2*n) .acquire (waitRecord true)) := by
    rw [prefix_reference_event profile e n value hshape rf co sc (10+n) (by omega)]
    exact polling_success_event profile n value e.observed rf co sc
  refine ⟨implicitCompleteEvent,controlEvent (4+2*n) .acquire (waitRecord true),hc,hw,?_⟩
  exact ⟨Or.inr (Or.inr ⟨.cluster,.cta,rfl,rfl,rfl,rfl⟩),rfl⟩

theorem actual_zero0_acquired (m : MBarrierMatching) (rules : (a).MBarrierProtocol m) :
    (a).bulkAcquiringCompletion m 7 (10+n) := by
  have hi : (a).asyncIssue? 4=some (⟨thread,3,0,0⟩,dataIssue) := by
    unfold ExecutionGraph.asyncIssue?
    rw [prefix_event profile e n value hshape rf co sc 4 (by omega)]
    rfl
  have he : (a).event? 7=some ((zeroData 3)[0]'(by decide)) := by
    rw [prefix_event profile e n value hshape rf co sc 7 (by omega)]
    rfl
  have hm : (a).mbarrier? (10+n)=some waiting := by
    rw [mbarrier_view profile e n value hshape rf co sc]
    exact polling_true_mbarrier profile n value e.observed rf co sc
  refine ⟨4,waiting,⟨⟨thread,3,0,0⟩,dataIssue,(zeroData 3)[0]'(by decide),hi,he,rfl⟩,?_,
    actual_wait_observes profile e n value hshape rf co sc m rules,
    ⟨9,actual_own_complete_tx profile e n value hshape rf co sc,
      actual_completion_scope profile e n value hshape rf co sc⟩,hm,rfl⟩
  simp [ExecutionGraph.memory?,he,zeroData,Event.memory?]

theorem actual_zero0_to_load (barriers : BarrierMatching) (m : MBarrierMatching)
    (rules : (a).MBarrierProtocol m) (i : Fin 8) :
    (a).wgmmaAwareCause barriers m ⟨1,i.val⟩ 7 (11+n) := by
  let address := zero0.footprint.byteAt i
  have hwrite : (a).memory? 7=
      some ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some zero0⟩ := by
    unfold ExecutionGraph.memory?
    rw [prefix_event profile e n value hshape rf co sc 7 (by omega)]
    rfl
  have hread : (a).memory? (11+n)=
      some ⟨.gpuThread thread,.load,⟨.weak,none,.generic⟩,some (readAccess value),none⟩ := by
    unfold ExecutionGraph.memory?
    rw [prefix_reference_event profile e n value hshape rf co sc (11+n) (by omega),
      polling_load_event profile n value e.observed rf co sc]
    rfl
  have hx : (a).accessesAddress 7 address ⟨1,i.val⟩ :=
    ⟨shared_zero_byte_resolves i,_,zero0,hwrite,Or.inr rfl,zero0.footprint.at_mem i⟩
  have hy : (a).accessesAddress (11+n) address ⟨1,i.val⟩ :=
    ⟨shared_zero_byte_resolves i,_,readAccess value,hread,Or.inl rfl,zero0.footprint.at_mem i⟩
  have hp : (a).po (10+n) (11+n) := by
    rw [po_view profile e n value hshape rf co sc]
    exact polling_wait_before_load profile n value e.observed rf co sc
  have hb : (a).bulkCompletionCause m ((a).wgmmaAwareBaseCausality barriers m) ⟨1,i.val⟩ 7 (11+n) :=
    ⟨10+n,address,address,actual_zero0_acquired profile e n value hshape rf co sc m rules,hx,hy,
      ⟨_,hwrite,rfl⟩,Or.inl ⟨_,hread,rfl⟩,Or.inl ⟨rfl,(a).po_into_wgmma_base barriers m hp⟩⟩
  exact Or.inl (Or.inr (Or.inl hb))

end Visibility
#print axioms actual_wait_observes
#print axioms actual_zero0_to_load

theorem complete_constraints_data_visible (profile : MachineProfile) (e : ObservedExecution (kernel profile))
    (w : ConsistencyWitness) (complete : e.execution.Complete) (constraints : CandidateConstraints e w) :
    ∃ n value,e.execution.events=polledRawEvents n value ∧
      ∀ i : Fin 8,(w.cause e) ⟨1,i.val⟩ 7 (11+n) := by
  obtain ⟨n,value,hshape⟩ := MetadataBootstrap.complete_component_polled_event_normal_form profile e complete ⟨w,constraints⟩
  refine ⟨n,value,hshape,?_⟩
  intro i
  exact actual_zero0_to_load profile e n value hshape w.rf w.co w.sc w.barriers w.mbarriers constraints.mbarriers i

#print axioms complete_constraints_data_visible

end PTX.Tests.TmaConsumer.ObservedMatching

namespace PTX.Tests.TmaConsumer.ObservedValues
open PTX.Model PTX.Tests.TmaDataExecution PTX.Tests.TmaConsumer
open PTX.Tests.TmaConsumer.ObservedMatching

section Values
variable (profile : MachineProfile) (e : ObservedExecution (kernel profile)) (n : Nat) (value : BitVec 64)
  (hshape : e.execution.events=polledRawEvents n value)
  (rf : PhysicalByte → WriteSource → Nat → Prop)
  (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => e.toGraph rf co sc
local notation "r" => pollingGraph profile n value e.observed rf co sc
include hshape

theorem prefix_memory (id : Nat) (hi : id < 15+n) :
    (g).memory? id=(r).memory? id := by
  unfold ExecutionGraph.memory?
  rw [prefix_reference_event profile e n value hshape rf co sc id hi]

theorem write_in_prefix (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes id byte written) : id < 15+n := by
  by_contra hn
  obtain ⟨operation,hm,access,hwrite,hphysical⟩ := hw
  change (g).memory? id=some operation at hm
  obtain ⟨event,he,hop⟩ : ∃ event,(g).event? id=some event ∧ event.memory?=some operation := by
    simpa only [ExecutionGraph.memory?,Option.bind_eq_some_iff] using hm
  obtain ⟨site,hs,rfl⟩ := suffix_observer profile e n value hshape rf co sc id event (by omega) he
  cases hop
  cases hwrite

theorem write_reference (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes id byte written) :
    (r).toByteGraph.writes id byte written := by
  have hi := write_in_prefix profile e n value hshape rf co sc id byte written hw
  obtain ⟨operation,hm,access,hwrite,hphysical⟩ := hw
  refine ⟨operation,?_,access,hwrite,hphysical⟩
  change (g).memory? id=some operation at hm
  change (r).memory? id=some operation
  rw [← prefix_memory profile e n value hshape rf co sc id hi]
  exact hm

theorem actual_write_cases (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (g).toByteGraph.writes id byte written) :
    (id=7 ∧ zero0.atPhysical memory.layout byte written) ∨
    (id=8 ∧ zero8.atPhysical memory.layout byte written) ∨
    (id=12+n ∧ (outputAccess value).atPhysical memory.layout byte written) :=
  polling_write_cases profile n value e.observed rf co sc id byte written
    (write_reference profile e n value hshape rf co sc id byte written hw)

theorem shared0_writer_unique (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation=1 ∧ byte.offset < 8)
    (hw : (g).toByteGraph.writes id byte written) : id=7 ∧ written=.bits 0 :=
  PollingValues.shared0_writer_unique profile n value e.observed rf co sc id byte written hb
    (write_reference profile e n value hshape rf co sc id byte written hw)

theorem actual_zero_write_byte (i : Fin 8) :
    (g).toByteGraph.writes 7 ⟨1,i.val⟩ (.bits 0) := by
  obtain ⟨operation,hm,access,hwrite,hphysical⟩ :=
    PollingValues.actual_zero_write_byte profile n value e.observed rf co sc i
  refine ⟨operation,?_,access,hwrite,hphysical⟩
  change (r).memory? 7=some operation at hm
  change (g).memory? 7=some operation
  rw [prefix_memory profile e n value hshape rf co sc 7 (by omega)]
  exact hm

theorem actual_load_read_byte (i : Fin 8) :
    (g).toByteGraph.reads (11+n) ⟨1,i.val⟩ (integerBytes 8 value i) := by
  obtain ⟨operation,hm,access,hread,hphysical⟩ :=
    PollingValues.actual_load_read_byte profile n value e.observed rf co sc i
  refine ⟨operation,?_,access,hread,hphysical⟩
  change (r).memory? (11+n)=some operation at hm
  change (g).memory? (11+n)=some operation
  rw [prefix_memory profile e n value hshape rf co sc (11+n) (by omega)]
  exact hm

variable (m : MBarrierMatching)
  (rules : (e.toGraph rf co sc).MBarrierProtocol m)
include rules

theorem actual_zero0_to_load (barriers : BarrierMatching) (i : Fin 8) :
    (g).wgmmaAwareCause barriers m ⟨1,i.val⟩ 7 (11+n) :=
  ObservedMatching.actual_zero0_to_load profile e n value hshape rf co sc barriers m rules i

omit rules in
theorem actual_no_load_write (byte : PhysicalByte) (written : SymbolicByte) :
    ¬ (g).toByteGraph.writes (11+n) byte written := by
  intro hw
  rcases actual_write_cases profile e n value hshape rf co sc (11+n) byte written hw with
    ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega

theorem actual_load_zero_write_no_race (barriers : BarrierMatching) :
    ¬ (g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers m) (11+n) 7 := by
  rintro ⟨byte,hconflict,hforward,hbackward,hstrong⟩
  rcases hconflict with ⟨_,_,(⟨⟨written,hw⟩,_⟩ | ⟨_,⟨written,hw⟩⟩)⟩
  · exact actual_no_load_write profile e n value hshape rf co sc byte written hw
  · have hz : zero0.atPhysical memory.layout byte written := by
      rcases actual_write_cases profile e n value hshape rf co sc 7 byte written hw with
        ⟨_,hz⟩ | ⟨h,_⟩ | ⟨h,_⟩
      · exact hz
      · omega
      · omega
    have hb := zero_physical_bounds zero0 (Or.inl rfl) byte written hz
    rcases byte with ⟨allocation,offset⟩
    have ha : allocation = 1 := hb.1
    have hi : offset < 8 := hb.2.2
    subst allocation
    exact hbackward (actual_zero0_to_load profile e n value hshape rf co sc m rules barriers ⟨offset,hi⟩)

theorem actual_load_untainted (barriers : BarrierMatching) (i : Fin 8) :
    ¬ (g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers m) (11+n) ⟨1,i.val⟩ := by
  rintro (⟨write,written,hw,hrace,_⟩ | ⟨first,last,a,b,ha,hb,hrace,_⟩)
  · obtain ⟨hwrite,_⟩ := shared0_writer_unique profile e n value hshape rf co sc write ⟨1,i.val⟩ written
      ⟨rfl,i.isLt⟩ hw
    subst write
    exact actual_load_zero_write_no_race profile e n value hshape rf co sc m rules barriers hrace
  · obtain ⟨hfirst,_⟩ := shared0_writer_unique profile e n value hshape rf co sc first ⟨1,i.val⟩ a
      ⟨rfl,i.isLt⟩ ha
    obtain ⟨hlast,_⟩ := shared0_writer_unique profile e n value hshape rf co sc last ⟨1,i.val⟩ b
      ⟨rfl,i.isLt⟩ hb
    subst first; subst last
    obtain ⟨byte,hconflict,_⟩ := hrace
    exact hconflict.1 rfl

theorem polled_load_value_from_enabled_laws (barriers : BarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers m)) :
    value = 0 := by
  apply integerBytes_injective 8 value 0
  intro i
  have hread := actual_load_read_byte profile e n value hshape rf co sc i
  have hwrite := actual_zero_write_byte profile e n value hshape rf co sc i
  have hz : integerBytes 8 value i = .bits 0 :=
    ByteGraph.observer_value_of_latest _ (g).po ((g).wgmmaAwareCause barriers m)
      laws.sources laws.values laws.writeBeforeRead (11+n) 7 ⟨1,i.val⟩
      (integerBytes 8 value i) (.bits 0) hread
      (actual_load_untainted profile e n value hshape rf co sc m rules barriers i) hwrite
      (fun written hw => (shared0_writer_unique profile e n value hshape rf co sc 7 ⟨1,i.val⟩ written
        ⟨rfl,i.isLt⟩ hw).2)
      (actual_zero0_to_load profile e n value hshape rf co sc m rules barriers i)
      (by
        intro source hs
        cases source with
        | initial => exact Or.inr (laws.coherenceStructure.2.2.2 ⟨1,i.val⟩ 7 (.bits 0) hwrite)
        | event write =>
          obtain ⟨written,hw⟩ := hs
          have heq := (shared0_writer_unique profile e n value hshape rf co sc write ⟨1,i.val⟩ written
            ⟨rfl,i.isLt⟩ hw).1
          subst write
          exact Or.inl rfl)
  rw [hz]
  simp [integerBytes,bitBytes]


omit rules in
theorem actual_output_write_byte (i : Fin 8) :
    (g).toByteGraph.writes (12+n) ⟨2,i.val⟩ (integerBytes 8 value i) := by
  obtain ⟨operation,hm,access,hwrite,hphysical⟩ :=
    PollingValues.actual_output_write_byte profile n value e.observed rf co sc i
  refine ⟨operation,?_,access,hwrite,hphysical⟩
  change (r).memory? (12+n)=some operation at hm
  change (g).memory? (12+n)=some operation
  rw [prefix_memory profile e n value hshape rf co sc (12+n) (by omega)]
  exact hm

omit rules in
theorem output_writer_unique (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hb : byte.allocation=2) (hw : (g).toByteGraph.writes id byte written) : id=12+n :=
  PollingValues.output_writer_unique profile n value e.observed rf co sc id byte written hb
    (write_reference profile e n value hshape rf co sc id byte written hw)

omit rules in
theorem actual_observer_read (site : GlobalObservationSite) (hs : site ∈ e.domain.sites) :
    ∃ id,(g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      (g).toByteGraph.reads id site.physical (e.observed site.physical) := by
  have hm : observerEvent geometry.launch site (e.observed site.physical) ∈ e.events := by
    rw [observed_events profile e n value hshape]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨site,hs,rfl⟩)
  obtain ⟨id,hid⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨operation,access,hop,hr,hphysical⟩ := e.observer_reads_site site hs
  refine ⟨id,hid,operation,?_,access,hr,hphysical⟩
  change e.events[id]?.bind Event.memory?=some operation
  rw [hid]
  exact hop

omit rules in
theorem output_to_observer (barriers : BarrierMatching) (matching : MBarrierMatching) (id : Nat)
    (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)))
    (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (outputAccess value).atPhysical memory.layout byte written) (hsite : byte=site.physical) :
    (g).wgmmaAwareCause barriers matching byte (12+n) id := by
  exact UnknownGraph.output_to_any_observer profile e afterTma.events n value tile (zeroData 3)
    hshape rfl rf co sc barriers matching id site hs he byte written hw hsite

omit rules in
theorem observer_not_racing (unique : (g).uniqueProgramPoints)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (id : Nat)
    (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical))) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) id other ∧
      ¬(g).toByteGraph.dataRace (g).po ((g).wgmmaAwareCause barriers matching) other id := by
  have hloop : afterArrive.tma2DElements geometry coord memory sequenceOracle spec tile (-2) 0 0=
      .ok (1,zeroData 3) := zero_elements_any_oracle sequenceOracle afterArrive
  exact MetadataBootstrap.observer_not_racing profile e afterTma.events n value tile (zeroData 3)
    hshape rfl rf co sc sequenceOracle 1 hloop unique barriers matching id site hs he

omit rules in
theorem output_observer_untainted (unique : (g).uniqueProgramPoints)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (id : Nat)
    (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical)))
    (byte : PhysicalByte) (hb : byte.allocation=2) :
    ¬(g).toByteGraph.tainted (g).po ((g).wgmmaAwareCause barriers matching) id byte := by
  rintro (⟨write,written,hw,hrace,_⟩ | ⟨first,last,a,b,ha,hb',hrace,_⟩)
  · exact (observer_not_racing profile e n value hshape rf co sc unique barriers matching id site hs he write).1 hrace
  · have hf := output_writer_unique profile e n value hshape rf co sc first byte a hb ha
    have hl := output_writer_unique profile e n value hshape rf co sc last byte b hb hb'
    subst first; subst last
    obtain ⟨_,hc,_⟩ := hrace
    exact hc.1 rfl

omit rules in
theorem output_matches_actual_store (unique : (g).uniqueProgramPoints) (barriers : BarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers m))
    (i : Fin 8) : e.observed ⟨2,i.val⟩=integerBytes 8 value i := by
  have hs : outputSite i ∈ e.domain.sites := every_domain_output_site e.domain i
  obtain ⟨id,he,hr⟩ := actual_observer_read profile e n value hshape rf co sc (outputSite i) hs
  have hw := actual_output_write_byte profile e n value hshape rf co sc i
  have hphysical : (outputAccess value).atPhysical memory.layout ⟨2,i.val⟩ (integerBytes 8 value i) :=
    ⟨(outputAccess value).footprint.byteAt i,MemoryAccess.atAddress_byteAt (outputAccess value) i,
      output_access_byte_resolves value i⟩
  apply ByteGraph.observer_value_of_latest _ (g).po ((g).wgmmaAwareCause barriers m)
    laws.sources laws.values laws.writeBeforeRead id (12+n) ⟨2,i.val⟩
    (e.observed ⟨2,i.val⟩) (integerBytes 8 value i) hr
    (output_observer_untainted profile e n value hshape rf co sc unique barriers m id (outputSite i) hs he _ rfl) hw
  · intro written hwrite
    have hp : (outputAccess value).atPhysical memory.layout ⟨2,i.val⟩ written := by
      rcases actual_write_cases profile e n value hshape rf co sc (12+n) ⟨2,i.val⟩ written hwrite with
        ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,hp⟩
      · omega
      · omega
      · exact hp
    exact output_payload_unique value i written hp
  · exact output_to_observer profile e n value hshape rf co sc barriers m id (outputSite i) hs he _ _ hphysical rfl
  · intro source hsource
    cases source with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 ⟨2,i.val⟩ (12+n) _ hw)
    | event write =>
      obtain ⟨written,hwrite⟩ := hsource
      have hid := output_writer_unique profile e n value hshape rf co sc write ⟨2,i.val⟩ written rfl hwrite
      subst write
      exact Or.inl rfl


omit rules in
theorem descriptor_observer_frame (barriers : BarrierMatching) (matching : MBarrierMatching)
    (laws : (g).toByteGraph.EnabledMemoryLaws (g).po ((g).wgmmaAwareCause barriers matching))
    (i : Fin 128) : e.observe ⟨0,i.val⟩=initialBytes ⟨0,i.val⟩ := by
  have hs : observationSite i ∈ e.domain.sites := every_domain_descriptor_site e.domain i
  obtain ⟨id,he,hr⟩ := actual_observer_read profile e n value hshape rf co sc (observationSite i) hs
  have hloop : afterArrive.tma2DElements geometry coord memory sequenceOracle spec tile (-2) 0 0=
      .ok (1,zeroData 3) := zero_elements_any_oracle sequenceOracle afterArrive
  have hframe : e.observed ⟨0,i.val⟩=initialBytes ⟨0,i.val⟩ :=
    ByteGraph.observer_value_of_no_write _ (g).po ((g).wgmmaAwareCause barriers matching)
      laws.sources laws.values id ⟨0,i.val⟩ (e.observed ⟨0,i.val⟩) hr
      (UnknownGraph.descriptor_untainted profile e afterTma.events n value tile (zeroData 3)
        hshape rfl rf co sc sequenceOracle 1 hloop barriers matching id _ rfl)
      (fun write written => UnknownGraph.no_descriptor_write profile e afterTma.events n value tile (zeroData 3)
        hshape rfl rf co sc sequenceOracle 1 hloop write _ written rfl)
  rw [e.observe_allocated 0 (BitVec.ofNat 64 (256+i.val)) ⟨0,i.val⟩ (descriptor_site_resolves i)]
  exact hframe

end Values

theorem complete_constraints_load_zero (profile : MachineProfile) (e : ObservedExecution (kernel profile))
    (w : ConsistencyWitness) (complete : e.execution.Complete) (constraints : CandidateConstraints e w) :
    ∃ n,e.execution.events=polledRawEvents n 0 := by
  obtain ⟨n,value,hshape⟩ := MetadataBootstrap.complete_component_polled_event_normal_form profile e complete ⟨w,constraints⟩
  have laws := constraints.memory (MetadataBootstrap.complete_constraints_no_mixed profile e w complete constraints)
  have hv := polled_load_value_from_enabled_laws profile e n value hshape w.rf w.co w.sc
    w.mbarriers constraints.mbarriers w.barriers laws
  exact ⟨n,hv ▸ hshape⟩

theorem complete_constraints_observed_output_zero (profile : MachineProfile)
    (e : ObservedExecution (kernel profile)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (constraints : CandidateConstraints e w) (i : Fin 8) :
    e.observe ⟨2,i.val⟩=.bits 0 := by
  obtain ⟨n,hshape⟩ := complete_constraints_load_zero profile e w complete constraints
  have laws := constraints.memory (MetadataBootstrap.complete_constraints_no_mixed profile e w complete constraints)
  have hout := output_matches_actual_store profile e n 0 hshape w.rf w.co w.sc w.mbarriers
    constraints.programPoints w.barriers laws i
  rw [e.observe_allocated 0 (BitVec.ofNat 64 i.val) ⟨2,i.val⟩ (output_site_resolves i)]
  simpa [integerBytes,bitBytes] using hout

theorem complete_component_observed_output_zero (profile : MachineProfile)
    (e : ObservedExecution (kernel profile))
    (complete : e.execution.Complete) (consistent : ComponentConsistent e) (i : Fin 8) :
    e.observe ⟨2,i.val⟩=.bits 0 := by
  obtain ⟨w,constraints⟩ := consistent
  exact complete_constraints_observed_output_zero profile e w complete constraints i

theorem complete_constraints_descriptor_frame (profile : MachineProfile)
    (e : ObservedExecution (kernel profile)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (constraints : CandidateConstraints e w) (i : Fin 128) :
    e.observe ⟨0,i.val⟩=initialBytes ⟨0,i.val⟩ := by
  obtain ⟨n,hshape⟩ := complete_constraints_load_zero profile e w complete constraints
  have laws := constraints.memory (MetadataBootstrap.complete_constraints_no_mixed profile e w complete constraints)
  exact descriptor_observer_frame profile e n 0 hshape w.rf w.co w.sc w.barriers w.mbarriers laws i

theorem complete_component_descriptor_frame (profile : MachineProfile)
    (e : ObservedExecution (kernel profile))
    (complete : e.execution.Complete) (consistent : ComponentConsistent e) (i : Fin 128) :
    e.observe ⟨0,i.val⟩=initialBytes ⟨0,i.val⟩ := by
  obtain ⟨w,constraints⟩ := consistent
  exact complete_constraints_descriptor_frame profile e w complete constraints i

#print axioms complete_component_observed_output_zero
#print axioms complete_component_descriptor_frame
end PTX.Tests.TmaConsumer.ObservedValues
