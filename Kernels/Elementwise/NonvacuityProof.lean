import Common.Proof.Execution.Memory.RealMemoryForwardRules
import Kernels.Elementwise.CorrectnessProof
namespace Elementwise
open PTX.Model
theorem run_parameters_of_answers {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (answers : ∀ slot,ParameterArgument slot)
    (ho : ∀ slot,argumentSource (initial:=initial) p slot (answers slot)) (count : Nat) (hc : count≤5) :
    runState (initial:=initial) p profile thread O count=parameterPrefix p thread answers count := by
  induction count with
  | zero=>rfl
  | succ count ih=>
    have hlt : count<5:=by omega
    let slot : ParameterSlot:=⟨count,hlt⟩
    let s:=parameterPrefix p thread answers count
    obtain ⟨hpc,hs,hq,hi⟩:=parameter_prefix_frame p thread answers count (by omega)
    have hstep:=MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O count
      s (parameterResult p thread s slot (answers slot).value (answers slot).encoded (answers slot).size)
      (.load (parameterLoad slot)) (ih (by omega)) hs
      (by change program[(parameterPrefix p thread answers count).pc]?=_;rw [hpc];exact source_parameter_fetch slot)
      (actual_parameter_load (initial:=initial) p thread s slot (answers slot).value (answers slot).encoded
        (answers slot).size (answers slot).typed (answers slot).encoding O
        (ho slot))
    change runState (initial:=initial) p profile thread O (count+1)=_ at hstep
    rw [hstep]
    simp [parameterPrefix,hlt,slot,s]
#print axioms run_parameters_of_answers

theorem run_index_of_parameters {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (hpc : s.pc=5) (hs : s.status=.running) (h5 : runState (initial:=initial) p profile thread O 5=s) :
    runState (initial:=initial) p profile thread O 9=afterIndex p thread s := by
  have h6 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 5
    s (afterBlock p thread s)
    (.scalar (.move (.unsigned .w32) 2 (.special .ctaidX))) h5 hs
    (by rw [hpc];rfl) (actual_move_block (initial:=initial) p profile thread O _)
  change runState (initial:=initial) p profile thread O 6=_ at h6
  have h7 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 6
    (afterBlock p thread s)
    (afterBlockSize p thread s)
    (.scalar (.move (.unsigned .w32) 3 (.special .ntidX))) h6
    (by simpa only [afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_move_block_size (initial:=initial) p profile thread O _)
  change runState (initial:=initial) p profile thread O 7=_ at h7
  have h8 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 7
    (afterBlockSize p thread s)
    (afterLocal p thread s)
    (.scalar (.move (.unsigned .w32) 4 (.special .tidX))) h7
    (by simpa only [afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_move_local (initial:=initial) p profile thread O _)
  change runState (initial:=initial) p profile thread O 8=_ at h8
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 8
    (afterLocal p thread s)
    (afterIndex p thread s)
    (.scalar (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4))) h8
    (by simpa only [afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_index_mad (initial:=initial) p profile thread O _)

theorem run_guard_of_parameters {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (n : BitVec 32)
    (hpc : s.pc=5) (hs : s.status=.running) (hrn : s.registers 1=some (.bits 32 n))
    (h5 : runState (initial:=initial) p profile thread O 5=s) :
    runState (initial:=initial) p profile thread O 11=afterGuard p thread s n := by
  have h9:=run_index_of_parameters (initial:=initial) p profile thread O s hpc hs h5
  have h10 := MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 9
    (afterIndex p thread s)
    (afterCompare p thread s n)
    (.scalar (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none)) h9
    (by simpa only [afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance] using hs)
    (by simp only [afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc];rfl)
    (actual_index_compare (initial:=initial) p profile thread O _ n hrn)
  change runState (initial:=initial) p profile thread O 10=_ at h10
  change MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) O (runState (initial:=initial) p profile thread O 10)=_
  rw [h10]
  have hcs : (afterCompare p thread s n).status=.running := by
    simpa only [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance] using hs
  have hcpc : (afterCompare p thread s n).pc=10 := by
    simp only [afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
      MachineState.write,MachineState.advance,hpc]
  simp only [MachineState.tick,hcs,hcpc]
  change (afterCompare p thread s n).step (geometry p) thread
    profile (memory (initial:=initial) p) O ⟨some ⟨0,false⟩,.scalar (.branch 17)⟩=_
  exact actual_index_branch (initial:=initial) p profile thread O _ n hs

#print axioms run_index_of_parameters
#print axioms run_guard_of_parameters

theorem actual_input_load {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (O : Oracle) (raw : BitVec 64) (x : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer (geometry p) thread inputLoad.address=.ok raw)
    (ho : O s.query=.scalar (.real .f32 x))
    (ha : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 x⟩ 4=.ok access) :
    s.evalLoad (geometry p) thread (memory (initial:=initial) p) O inputLoad=.ok (inputResult p thread s x access) := by
  have result:=RealMemory.actual_load (geometry p) thread (memory (initial:=initial) p) O s
    inputLoad.dst inputLoad.address raw x access hp (by rfl) ho ha
  exact result

theorem actual_output_store {initial : InitialMemory} (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte)
    (hp : s.memoryPointer (geometry p) thread outputStore.address=.ok raw)
    (hv : s.registers 14=some (.real .f32 value))
    (ha : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global raw
      ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access) :
    s.evalStore (geometry p) thread (memory (initial:=initial) p) outputStore=.ok (outputResult p thread s access) := by
  have hop : s.operand (geometry p) thread outputStore.value=.ok (.real .f32 value) := by
    simp [outputStore,MachineState.operand,hv]
  have hspace:=(actual_global4_shape (initial:=initial) p thread raw value access ha).1
  have parametersWritable : MachineState.checkEntryParameterWrite (memory (initial:=initial) p) ((geometry p).threadId thread) access.footprint=.ok ():=by
    rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl,hspace]
  simp only [MachineState.evalStore]
  rw [hp]
  simp only [bind,Except.bind]
  rw [hop]
  simp [parametersWritable,inputLoad,outputStore,MachineState.requireTransferType,ScalarType.acceptsRegister,MachineState.requireType,hop,ScalarType.accepts,
    encodeMemoryValue,FloatFormat.bytes,ha,hspace,ordinaryStoreWritable,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,outputResult,
    pure,bind,Except.bind,Except.pure,Except.mapError]
#print axioms actual_input_load
#print axioms actual_output_store


theorem run_thread_data {initial : InitialMemory} (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (d : ThreadData)
    (hd : d.valid (initial:=initial) p thread) (ha : d.launchAndQueries (initial:=initial) p O) :
    runState (initial:=initial) p profile thread O 18=d.final p thread := by
  let s:=d.state p thread
  have h5 : runState (initial:=initial) p profile thread O 5=s :=
    run_parameters_of_answers (initial:=initial) p profile thread O d.answers ha.1 5 (by omega)
  obtain ⟨hpc,hs,hq,hi⟩:=parameter_prefix_frame p thread d.answers 5 (by omega)
  change s.pc=5 at hpc
  change s.status=.running at hs
  change s.query=0 at hq
  have hx : s.registers 6=some (.bits 64 d.xptr) :=
    (parameter_prefix_register p thread d.answers 0).trans (congrArg some hd.1)
  have hy : s.registers 7=some (.bits 64 d.yptr) :=
    (parameter_prefix_register p thread d.answers 1).trans (congrArg some hd.2.1)
  have hn : s.registers 1=some (.bits 32 d.n) :=
    (parameter_prefix_register p thread d.answers 2).trans (congrArg some hd.2.2.1)
  have halpha : s.registers 11=some (.real .f32 d.alpha) :=
    (parameter_prefix_register p thread d.answers 3).trans (congrArg some hd.2.2.2.1)
  have hbeta : s.registers 12=some (.real .f32 d.beta) :=
    (parameter_prefix_register p thread d.answers 4).trans (congrArg some hd.2.2.2.2.1)
  have h11:=run_guard_of_parameters (initial:=initial) p profile thread O s d.n hpc hs hn h5
  have hv:=hd.2.2.2.2.2
  cases ho : d.outcome with
  | inactive=>
    rw [ho] at hv
    have h12:=inactive_run_exits (initial:=initial) p profile thread O s d.n hs hv h11
    have h12exit : (runState (initial:=initial) p profile thread O 12).status=.exited := by rw [h12];rfl
    have hfreeze:=MachineState.run_after_exit program (geometry p) thread profile (memory (initial:=initial) p) O
      12 6 h12exit
    change runState (initial:=initial) p profile thread O 18=runState (initial:=initial) p profile thread O 12 at hfreeze
    rw [hfreeze,h12]
    simp only [ThreadData.final,ho]
    rfl
  | active x read write=>
    rw [ho] at hv
    have h13:=active_run_input_pointer (initial:=initial) p profile thread O s d.n d.xptr hpc hs hx hv.1 h11
    let inputState:=afterInputPointer p thread s d.n d.xptr
    have h13s : inputState.status=.running := by
      simp [inputState,afterInputPointer,afterOffset,afterGuard,hv.1,afterCompare,afterIndex,
        afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hs]
    have h13pc : inputState.pc=13 := by
      simp [inputState,afterInputPointer,afterOffset,afterGuard,hv.1,afterCompare,afterIndex,
        afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hpc]
    have hinput : inputState.evalLoad (geometry p) thread (memory (initial:=initial) p) O inputLoad=
        .ok (inputResult p thread inputState x read) :=
      actual_input_load (initial:=initial) p thread inputState O
        (d.xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)) x read
        (by change Except.ok ((d.xptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)).setWidth 64+0)=_;simp)
        (by
          have ha5:=ha.2
          rw [ho] at ha5
          simpa [inputState,afterInputPointer,afterOffset,afterGuard,hv.1,afterCompare,afterIndex,
            afterLocal,afterBlockSize,afterBlock,MachineState.write,MachineState.advance,hq] using ha5)
        hv.2.1
    have h14:=MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 13
      inputState (inputResult p thread inputState x read) (.load inputLoad) h13 h13s
      (by rw [h13pc];rfl) hinput
    have h16:=active_run_before_store (initial:=initial) p profile thread O s d.n d.xptr d.yptr d.alpha x d.beta read
      hpc hs halpha hbeta hy hv.1 h14
    let beforeStore:=afterOutputPointer p thread s d.n d.xptr d.yptr d.alpha x d.beta read
    have h16s : beforeStore.status=.running := by
      simp [beforeStore,afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,hv.1,
        afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
        MachineState.write,MachineState.advance,MachineState.emitMemory,hs]
    have h16pc : beforeStore.pc=16 := by
      simp [beforeStore,afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,hv.1,
        afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,
        MachineState.write,MachineState.advance,MachineState.emitMemory,hpc]
    have hstore : beforeStore.evalStore (geometry p) thread (memory (initial:=initial) p) outputStore=
        .ok (outputResult p thread beforeStore write) :=
      actual_output_store (initial:=initial) p thread beforeStore
        (d.yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)) (d.alpha*x+d.beta) write
        (by change Except.ok ((d.yptr+BitVec.ofNat 64 ((indexWord p thread).toNat*4)).setWidth 64+0)=_;simp)
        (by simp [beforeStore,afterOutputPointer,afterFma,MachineState.write,MachineState.advance,PTX.put])
        hv.2.2
    have h17:=MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 16
      beforeStore (outputResult p thread beforeStore write) (.store outputStore) h16 h16s
      (by rw [h16pc];rfl) hstore
    have h17s : (outputResult p thread beforeStore write).status=.running:=h16s
    have h17pc : (outputResult p thread beforeStore write).pc=17 := by
      change beforeStore.pc+1=17
      omega
    have h18:=MachineState.run_step_of_eval program (geometry p) thread profile (memory (initial:=initial) p) O 17
      (outputResult p thread beforeStore write) (exitResult p thread (outputResult p thread beforeStore write))
      (.scalar .exit) h17 h17s (by rw [h17pc];rfl) rfl
    simpa only [ThreadData.final,ho] using h18
#print axioms run_thread_data


noncomputable def witnessOracle (p : Params) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (thread : ThreadCoord (geometry p)) : Oracle := fun query=>
  match query with
  | 0=>.scalar (.real .f32 (if hi : index p thread<p.n.toNat then xs ⟨index p thread,hi⟩ else 0))
  | _=>.scalar (.bits 32 0)

noncomputable def witnessData (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (thread : ThreadCoord (geometry p)) : ThreadData :=
  ⟨parameterArguments p alpha beta,p.x,p.y,p.n,alpha,beta,
    if hi : index p thread<p.n.toNat then .active (xs ⟨index p thread,hi⟩)
      (bufferAccess p .x ⟨index p thread,hi⟩ (xs ⟨index p thread,hi⟩) (pre.noWrap .x))
      (bufferAccess p .y ⟨index p thread,hi⟩ (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))
    else .inactive⟩

theorem witness_data_valid (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (thread : ThreadCoord (geometry p)) :
    (witnessData p initial xs alpha beta pre thread).valid (initial:=initial) p thread := by
  have hword : (indexWord p thread).toNat=index p thread :=
    index_word_no_wrap p thread pre.indexNoWrap
  by_cases hi : index p thread<p.n.toNat
  · simp only [witnessData,hi,↓reduceDIte,ThreadData.valid]
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
    · change decide (p.n.toNat≤(indexWord p thread).toNat)=false
      rw [hword]
      exact decide_eq_false (by omega)
    · simpa only [elementAddress,Params.pointer,hword,Nat.mul_comm] using
        buffer_access_valid p initial xs alpha beta pre thread .x ⟨index p thread,hi⟩ (xs ⟨index p thread,hi⟩)
    · simpa only [elementAddress,Params.pointer,hword,Nat.mul_comm] using
        buffer_access_valid p initial xs alpha beta pre thread .y ⟨index p thread,hi⟩
          (alpha*xs ⟨index p thread,hi⟩+beta)
  · simp only [witnessData,hi,↓reduceDIte,ThreadData.valid]
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    change decide (p.n.toNat≤(indexWord p thread).toNat)=true
    rw [hword]
    exact decide_eq_true (by omega)

theorem witness_data_answers (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (thread : ThreadCoord (geometry p)) :
    (witnessData p initial xs alpha beta pre thread).launchAndQueries (initial:=initial) p (witnessOracle p xs alpha beta thread) := by
  constructor
  · intro slot
    change argumentSource (initial:=initial) p slot (parameterArguments p alpha beta slot)
    exact pre_argument_source p initial xs alpha beta pre slot
  · by_cases hi : index p thread<p.n.toNat
    · simp [witnessData,hi,witnessOracle]
    · simp [witnessData,hi]

noncomputable def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) : ExecutionCandidate (kernel p profile initial) :=
  ⟨fun thread=>witnessOracle p xs alpha beta thread,fun _=>18⟩

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) :
    (witnessExecution p profile initial xs alpha beta).Complete := by
  intro thread
  change (runState (initial:=initial) p profile thread (witnessOracle p xs alpha beta thread) 18).status=.exited
  rw [run_thread_data p profile thread _ (witnessData p initial xs alpha beta pre thread)
    (witness_data_valid p initial xs alpha beta pre thread)
    (witness_data_answers p initial xs alpha beta pre thread)]
  unfold ThreadData.final
  split <;> rfl
#print axioms witness_data_valid
#print axioms witness_data_answers
#print axioms witness_execution_complete


def observationSite (p : Params) (pair : Buffer × Fin (4*p.n.toNat)) : GlobalObservationSite :=
  ⟨⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer pair.1).toNat+pair.2.val)⟩,
    ⟨allocation pair.1,pair.2.val⟩⟩
def observationPairs (p : Params) : List (Buffer × Fin (4*p.n.toNat)) :=
  ([.x,.y] : List Buffer).product (List.finRange (4*p.n.toNat))
def observationSites (p : Params) : List GlobalObservationSite :=
  (observationPairs p).map (observationSite p)

theorem observation_pair_mem (p : Params) (buffer : Buffer) (i : Fin (4*p.n.toNat)) :
    (buffer,i) ∈ observationPairs p := by cases buffer <;> simp [observationPairs]
theorem observation_physical_injective (p : Params) :
    Function.Injective (fun pair : Buffer × Fin (4*p.n.toNat)=>(observationSite p pair).physical) := by
  intro x y h
  have ha:=congrArg PhysicalByte.allocation h
  have ho:=congrArg PhysicalByte.offset h
  rcases x with ⟨xb,xi⟩
  rcases y with ⟨yb,yi⟩
  have hi : xi=yi:=Fin.ext ho
  subst yi
  have hb : xb=yb := by cases xb <;> cases yb <;> simp_all [observationSite,allocation]
  subst yb;rfl
theorem observation_sites_unique (p : Params) :
    ((observationSites p).map GlobalObservationSite.physical).Nodup := by
  have hb : ([Buffer.x,.y] : List Buffer).Nodup:=by decide
  have hp:=hb.product (List.nodup_finRange (4*p.n.toNat))
  simp only [observationSites,List.map_map]
  exact hp.map (observation_physical_injective p)

theorem observation_sites_cover {initial : InitialMemory} (p : Params) (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (h : (memory (initial:=initial) p).layout ⟨.global device,offset⟩=some physical) :
    physical ∈ (observationSites p).map GlobalObservationSite.physical := by
  simp only [memory] at h
  split at h
  · split at h
    · rename_i hmem
      have hi : offset.toNat-p.x.toNat<4*p.n.toNat:=by omega
      let i : Fin (4*p.n.toNat):=⟨offset.toNat-p.x.toNat,hi⟩
      cases h
      exact List.mem_map.mpr ⟨observationSite p (.x,i),
        List.mem_map.mpr ⟨(.x,i),observation_pair_mem p .x i,rfl⟩,rfl⟩
    · split at h
      · rename_i hmem
        have hi : offset.toNat-p.y.toNat<4*p.n.toNat:=by omega
        let i : Fin (4*p.n.toNat):=⟨offset.toNat-p.y.toNat,hi⟩
        cases h
        exact List.mem_map.mpr ⟨observationSite p (.y,i),
          List.mem_map.mpr ⟨(.y,i),observation_pair_mem p .y i,rfl⟩,rfl⟩
      · cases h
  · cases h

def observationDomain (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) : GlobalObservationDomain (memory (initial:=initial) p).layout where
  sites:=observationSites p
  global:=by
    intro site hs
    obtain ⟨pair,_,rfl⟩:=List.mem_map.mp hs
    exact ⟨p.launch.device,rfl⟩
  resolved:=by
    intro site hs
    obtain ⟨⟨buffer,i⟩,_,rfl⟩:=List.mem_map.mp hs
    exact pre_buffer_layout p initial xs alpha beta pre buffer i.val i.isLt
  unique:=observation_sites_unique p
  covers:=observation_sites_cover (initial:=initial) p

noncomputable def resultMemory (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) : InitialMemory := fun byte=>
  if byte.allocation=1 then
    if hi : byte.offset<4*p.n.toNat then
      realBytes .f32 (alpha*xs ⟨byte.offset/4,by omega⟩+beta)
        ⟨byte.offset%4,by change byte.offset%4<4;omega⟩
    else initial byte
  else initial byte

noncomputable def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) :
    ObservedExecution (kernel p profile initial) :=
  ⟨witnessExecution p profile initial xs alpha beta,observationDomain p initial xs alpha beta pre,
    resultMemory p initial xs alpha beta⟩

theorem witness_thread_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (thread : ThreadCoord (geometry p)) :
    (witnessExecution p profile initial xs alpha beta).threadEvents thread=
      (witnessData p initial xs alpha beta pre thread).events p thread := by
  change (runState (initial:=initial) p profile thread (witnessOracle p xs alpha beta thread) 18).events=_
  rw [run_thread_data p profile thread _ (witnessData p initial xs alpha beta pre thread)
    (witness_data_valid p initial xs alpha beta pre thread)
    (witness_data_answers p initial xs alpha beta pre thread)]
  exact final_events (initial:=initial) p thread _ (witness_data_valid p initial xs alpha beta pre thread)
#print axioms observation_sites_unique
#print axioms observation_sites_cover
#print axioms witness_thread_events


def sameThreadIncreasing (x y : Event SymbolicByte) : Prop :=
  ∀ first last,x.programPoint=some first → y.programPoint=some last →
    first.thread=last.thread → first.instruction<last.instruction

theorem data_events_program_owner (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (he : event ∈ d.events p thread)
    (point : ProgramPoint) (hp : event.programPoint=some point) :
    point.thread=(geometry p).threadId thread ∧ point.slot=0 ∧ point.phase=0 := by
  simp only [ThreadData.events,List.mem_append,List.mem_singleton] at he
  rcases he with ((hstart | hpar)|hactive)|hexit
  · subst event;cases hp;exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hpar
    cases hp;exact ⟨rfl,rfl,rfl⟩
  · cases ho : d.outcome with
    | inactive=>simp [ho] at hactive
    | active x read write=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hactive
      rcases hactive with rfl | rfl <;> cases hp <;> exact ⟨rfl,rfl,rfl⟩
  · subst event;cases hp;exact ⟨rfl,rfl,rfl⟩

theorem data_events_increasing (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData) :
    (d.events p thread).Pairwise sameThreadIncreasing := by
  cases ho : d.outcome <;>
    simp [ThreadData.events,ThreadData.exitInstruction,ho,List.finRange,sameThreadIncreasing,
      parameterEvent,inputEvent,outputEvent,exitEvent,Event.programPoint,EventOrigin.programPoint]
#print axioms data_events_program_owner
#print axioms data_events_increasing


theorem witness_raw_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) :
    (witnessExecution p profile initial xs alpha beta).events.Pairwise sameThreadIncreasing := by
  change ((geometry p).threadCoords.flatMap
    (witnessExecution p profile initial xs alpha beta).threadEvents).Pairwise sameThreadIncreasing
  apply List.pairwise_flatMap.mpr
  constructor
  · intro thread ht
    rw [witness_thread_events p profile initial xs alpha beta pre thread]
    exact data_events_increasing p thread _
  · apply List.Pairwise.imp _ (geometry p).threadCoords_nodup
    intro first last hne x hx y hy a b hxa hyb heq
    rw [witness_thread_events p profile initial xs alpha beta pre first] at hx
    rw [witness_thread_events p profile initial xs alpha beta pre last] at hy
    have hfirst:=(data_events_program_owner p first _ x hx a hxa).1
    have hlast:=(data_events_program_owner p last _ y hy b hyb).1
    exact False.elim (hne ((geometry p).threadId_injective (hfirst.symm.trans (heq.trans hlast))))

theorem witness_events_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) :
    (witnessObserved p profile initial xs alpha beta pre).events.Pairwise sameThreadIncreasing := by
  let e:=witnessObserved p profile initial xs alpha beta pre
  have hobs : e.observerEvents.Pairwise sameThreadIncreasing := by
    unfold ObservedExecution.observerEvents
    rw [List.pairwise_map]
    apply List.pairwise_of_forall
    intro a b first last hfirst hlast heq
    cases hfirst
  have hobsnone (event : Event SymbolicByte) (he : event ∈ e.observerEvents) : event.programPoint=none := by
    obtain ⟨site,hs,rfl⟩:=List.mem_map.mp he
    rfl
  change e.events.Pairwise sameThreadIncreasing
  unfold ObservedExecution.events
  apply List.pairwise_append.mpr
  refine ⟨?_,hobs,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨?_,by simp,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨by simp,witness_raw_increasing p profile initial xs alpha beta pre,?_⟩
      intro x hx y hy a b hxa hyb heq
      have hxeq:=List.mem_singleton.mp hx
      subst x
      cases hxa
    · intro x hx y hy a b hxa hyb heq
      have hyeq:=List.mem_singleton.mp hy
      subst y
      cases hyb
  · intro x hx y hy a b hxa hyb heq
    rw [hobsnone y hy] at hyb
    cases hyb
#print axioms witness_raw_increasing
#print axioms witness_events_increasing


theorem witness_program_points_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp _ (witness_events_increasing p profile initial xs alpha beta pre)
  intro x y hxy first hfirst last hlast heq
  subst last
  have hbad:=hxy first first hfirst hlast rfl
  omega

theorem witness_po_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).po x y) :
    x<y := by
  let g:=(witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc
  obtain ⟨first,last,hfirst,hlast,hbefore⟩:=h
  change g.programPoint x=some first at hfirst
  change g.programPoint y=some last at hlast
  have hne : x≠y := by
    intro heq;subst y
    exact first.before_irreflexive (by
      have hp : first=last:=Option.some.inj (hfirst.symm.trans hlast)
      simpa only [hp] using hbefore)
  by_contra hnot
  have hrev : y<x:=by omega
  cases hx : g.event? x with
  | none=>simp [ExecutionGraph.programPoint,hx] at hfirst
  | some ex=>
    cases hy : g.event? y with
    | none=>simp [ExecutionGraph.programPoint,hy] at hlast
    | some ey=>
      simp only [ExecutionGraph.programPoint,hx,Option.bind_some] at hfirst
      simp only [ExecutionGraph.programPoint,hy,Option.bind_some] at hlast
      obtain ⟨hxb,hxval⟩:=List.getElem?_eq_some_iff.mp hx
      obtain ⟨hyb,hyval⟩:=List.getElem?_eq_some_iff.mp hy
      have hpair:=(witness_events_increasing p profile initial xs alpha beta pre).rel_getElem_of_lt hyb hxb hrev
      rw [hyval,hxval] at hpair
      have hbad:=hpair last first hlast hfirst hbefore.1.symm
      have hb:=hbefore.2
      omega
#print axioms witness_program_points_unique
#print axioms witness_po_forward


theorem data_events_basic (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (he : event ∈ d.events p thread) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  simp only [ThreadData.events,List.mem_append,List.mem_singleton] at he
  rcases he with ((hstart | hpar)|hactive)|hexit
  · subst event
    simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hpar
    simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,parameterEvent,EventOrigin.participant]
  · cases ho : d.outcome with
    | inactive=>simp [ho] at hactive
    | active x read write=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hactive
      rcases hactive with rfl | rfl <;>
        simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,inputEvent,outputEvent,
          inputOperation,outputOperation,EventOrigin.participant]
  · subst event
    simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,exitEvent]

theorem witness_event_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).event? id=some event) :
    event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩ ∨
    (∃ thread,event ∈ (witnessData p initial xs alpha beta pre thread).events p thread) ∨
    event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ ∨
    (∃ site ∈ observationSites p,event=
      observerEvent (geometry p).launch site (resultMemory p initial xs alpha beta site.physical)) := by
  have hm : event ∈ (witnessObserved p profile initial xs alpha beta pre).events:=List.mem_of_getElem? he
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hm
  rcases hm with ((hstart | hraw)|hend)|hobs
  · exact Or.inl hstart
  · obtain ⟨thread,ht⟩:=((witnessObserved p profile initial xs alpha beta pre).execution.event_mem event).mp hraw
    change event ∈ (witnessExecution p profile initial xs alpha beta).threadEvents thread at ht
    rw [witness_thread_events p profile initial xs alpha beta pre thread] at ht
    exact Or.inr (Or.inl ⟨thread,ht⟩)
  · exact Or.inr (Or.inr (Or.inl hend))
  · obtain ⟨site,hs,rfl⟩:=List.mem_map.mp hobs
    exact Or.inr (Or.inr (Or.inr ⟨site,hs,rfl⟩))

theorem witness_event_basic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).event? id=some event) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  rcases witness_event_partition p profile initial xs alpha beta pre rf co sc id event he with
    rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · exact data_events_basic p thread _ event ht
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,observerEvent,EventOrigin.participant]
#print axioms witness_event_basic


theorem witness_any_data_parameters {initial : InitialMemory} (p : Params) (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ)
    (pre : Pre p initial xs alpha beta)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid (initial:=initial) p thread) (ha : d.launchAndQueries (initial:=initial) p (witnessOracle p xs alpha beta thread)) :
    d.xptr=p.x ∧ d.yptr=p.y ∧ d.n=p.n ∧ d.alpha=alpha ∧ d.beta=beta := by
  exact data_parameters_of_sources p initial xs alpha beta pre thread d hd ha.1

theorem witness_any_input_value (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid (initial:=initial) p thread) (ha : d.launchAndQueries (initial:=initial) p (witnessOracle p xs alpha beta thread))
    (x : ℝ) (read write : MemoryAccess SymbolicByte) (ho : d.outcome=.active x read write) :
    ∃ hi : index p thread<p.n.toNat,x=xs ⟨index p thread,hi⟩ := by
  obtain ⟨_,_,hn,_,_⟩:=witness_any_data_parameters (initial:=initial) p xs alpha beta pre thread d hd ha
  have hv:=hd.2.2.2.2.2
  rw [ho] at hv
  have hi:=active_index_lt p thread pre.indexNoWrap (by simpa only [hn] using hv.1)
  refine ⟨hi,?_⟩
  apply scalar_real_injective .f32
  apply OracleValue.scalar.inj
  have hao:=ha.2
  rw [ho] at hao
  exact hao.symm.trans (by simp [witnessOracle,hi])
#print axioms witness_any_data_parameters
#print axioms witness_any_input_value

theorem witness_any_active_accesses (p : Params) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid (initial:=initial) p thread) (ha : d.launchAndQueries (initial:=initial) p (witnessOracle p xs alpha beta thread))
    (x : ℝ) (read write : MemoryAccess SymbolicByte) (ho : d.outcome=.active x read write) :
    ∃ hi : index p thread<p.n.toNat,
      read=bufferAccess p .x ⟨index p thread,hi⟩ x (pre.noWrap .x) ∧
      write=bufferAccess p .y ⟨index p thread,hi⟩ (alpha*x+beta) (pre.noWrap .y) := by
  obtain ⟨hx,hy,hn,halpha,hbeta⟩:=
    witness_any_data_parameters (initial:=initial) p xs alpha beta pre thread d hd ha
  have hv:=hd.2.2.2.2.2
  rw [ho] at hv
  have hindex : index p thread<p.n.toNat :=
    active_index_lt p thread pre.indexNoWrap (by simpa only [hn] using hv.1)
  have hword : (indexWord p thread).toNat=index p thread :=
    index_word_no_wrap p thread pre.indexNoWrap
  refine ⟨hindex,?_,?_⟩
  · have hactual : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
        (elementAddress p .x (index p thread)) ⟨4,by decide,realBytes .f32 x⟩ 4=.ok read := by
      simpa only [hx,hword,elementAddress,Params.pointer,Nat.mul_comm] using hv.2.1
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial xs alpha beta pre thread
      .x ⟨index p thread,hindex⟩ x))
  · have hwrite:=hv.2.2
    rw [halpha,hbeta] at hwrite
    have hactual : MachineState.makeMemoryAccess (memory (initial:=initial) p) ((geometry p).threadId thread) .global
        (elementAddress p .y (index p thread)) ⟨4,by decide,realBytes .f32 (alpha*x+beta)⟩ 4=.ok write := by
      simpa only [hy,hword,halpha,hbeta,elementAddress,Params.pointer,Nat.mul_comm] using hwrite
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial xs alpha beta pre thread
      .y ⟨index p thread,hindex⟩ (alpha*x+beta)))

#print axioms witness_any_active_accesses

theorem witness_write_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4),
      ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).event? id=some
        (outputEvent p thread (bufferAccess p .y ⟨index p thread,hi⟩
          (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))) ∧
      byte=⟨1,4*index p thread+j.val⟩ ∧
      value=realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j := by
  obtain ⟨thread,d,x,read,write,hd,ha,ho,hfinal,hevent,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial (witnessObserved p profile initial xs alpha beta pre)
      (witness_execution_complete p profile initial xs alpha beta pre) rf co sc id byte value h
  obtain ⟨hi,hread,hwrite⟩:=witness_any_active_accesses p initial xs alpha beta pre thread d hd ha x read write ho
  obtain ⟨hi2,hinput⟩:=witness_any_input_value p initial xs alpha beta pre thread d hd ha x read write ho
  have hcanonical : write=bufferAccess p .y ⟨index p thread,hi⟩
      (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y) := by
    simpa only [hinput] using hwrite
  rw [hcanonical] at hevent hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial xs alpha beta pre .y
    ⟨index p thread,hi⟩ (alpha*xs ⟨index p thread,hi⟩+beta) byte value hphysical
  exact ⟨thread,hi,j,hevent,hbyte,hvalue⟩

theorem witness_writes_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).toByteGraph.writes y byte vy) :
    x=y ∧ vx=vy := by
  obtain ⟨tx,hix,jx,hex,hbx,hvx⟩:=witness_write_cases p profile initial xs alpha beta pre rf co sc x byte vx hx
  obtain ⟨ty,hiy,jy,hey,hby,hvy⟩:=witness_write_cases p profile initial xs alpha beta pre rf co sc y byte vy hy
  have hoff:=congrArg PhysicalByte.offset (hbx.symm.trans hby)
  have ht : tx=ty := by
    apply index_injective p
    have hjx:=jx.isLt
    have hjy:=jy.isLt
    change 4*index p tx+jx.val=4*index p ty+jy.val at hoff
    omega
  subst ty
  have hj : jx=jy := Fin.ext (by
    change 4*index p tx+jx.val=4*index p tx+jy.val at hoff;omega)
  subst jy
  constructor
  · apply witness_program_points_unique p profile initial xs alpha beta pre rf co sc x y
      ⟨(geometry p).threadId tx,17,0,0⟩
    · simp [ExecutionGraph.programPoint,hex,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hey,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact hvx.trans hvy.symm

theorem witness_write_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    value=resultMemory p initial xs alpha beta byte := by
  obtain ⟨thread,hi,j,he,hbyte,hvalue⟩:=witness_write_cases p profile initial xs alpha beta pre rf co sc id byte value h
  have hj:=j.isLt
  have hb : 4*index p thread+j.val<4*p.n.toNat:=by omega
  have hq : (4*index p thread+j.val)/4=index p thread:=by omega
  have hm : (4*index p thread+j.val)%4=j.val:=by omega
  rw [hvalue,hbyte]
  simp [resultMemory,hb,hq,hm]
  rfl
#print axioms witness_write_cases
#print axioms witness_writes_unique
#print axioms witness_write_result


theorem witness_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte)
    (h : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (slot : ParameterSlot),
      op=parameterOperation p thread slot (parameterArguments p alpha beta slot)) ∨
    (∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat),
      op=inputOperation p thread
        (bufferAccess p .x ⟨index p thread,hi⟩ (xs ⟨index p thread,hi⟩) (pre.noWrap .x))) ∨
    (∃ (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat),
      op=outputOperation p thread
        (bufferAccess p .y ⟨index p thread,hi⟩ (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))) ∨
    (∃ site ∈ observationSites p,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>resultMemory p initial xs alpha beta site.physical⟩,none⟩) := by
  cases he : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    rcases witness_event_partition p profile initial xs alpha beta pre rf co sc id event he with
      rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
    · cases hm
    · simp only [ThreadData.events,List.mem_append,List.mem_singleton] at ht
      rcases ht with ((hstart | hparam)|hactive)|hexit
      · subst event;cases hm
      · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hparam
        exact Or.inl ⟨thread,slot,(Option.some.inj hm).symm⟩
      · by_cases hi : index p thread<p.n.toNat
        · simp only [witnessData,hi,↓reduceDIte,List.mem_cons,List.not_mem_nil,or_false] at hactive
          rcases hactive with rfl | rfl
          · exact Or.inr (Or.inl ⟨thread,hi,(Option.some.inj hm).symm⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨thread,hi,(Option.some.inj hm).symm⟩))
        · simp [witnessData,hi] at hactive
      · subst event;cases hm
    · cases hm
    · exact Or.inr (Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm⟩))

theorem witness_parameter_payload (p : Params) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (slot : ParameterSlot) (i : Fin (parameterArguments p alpha beta slot).encoded.size) :
    (parameterArguments p alpha beta slot).encoded.bytes i=initial ⟨2,slotOffset slot+i.val⟩ := by
  fin_cases slot
  · simpa [slotOffset,parameterArguments] using (pre_parameter_x p initial xs alpha beta pre i).symm
  · simpa [slotOffset,parameterArguments] using (pre_parameter_y p initial xs alpha beta pre i).symm
  · simpa [slotOffset,parameterArguments] using (pre_parameter_n p initial xs alpha beta pre i).symm
  · simpa [slotOffset,parameterArguments] using (pre_parameter_alpha p initial xs alpha beta pre i).symm
  · simpa [slotOffset,parameterArguments] using (pre_parameter_beta p initial xs alpha beta pre i).symm

theorem witness_parameter_read_initial (p : Params) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (slot : ParameterSlot) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (parameterAccess p slot (parameterArguments p alpha beta slot).encoded
      (parameterArguments p alpha beta slot).size).atPhysical (memory (initial:=initial) p).layout byte value) :
    byte.allocation=2 ∧ value=initial byte := by
  obtain ⟨i,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hres:=parameter_byte_resolves (initial:=initial) p slot (parameterArguments p alpha beta slot).encoded
    (parameterArguments p alpha beta slot).size i
  have hb:=Option.some.inj (hl.symm.trans hres)
  constructor
  · exact congrArg PhysicalByte.allocation hb
  · rw [hb]
    exact hv.symm.trans (witness_parameter_payload p initial xs alpha beta pre slot i)

theorem witness_store_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ id,((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).event? id=some
      (outputEvent p thread (bufferAccess p .y ⟨index p thread,hi⟩
        (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))) ∧
      ∀ j : Fin 4,((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).toByteGraph.writes
        id ⟨1,4*index p thread+j.val⟩ (realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j) := by
  let access:=bufferAccess p .y ⟨index p thread,hi⟩
    (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y)
  have ht : outputEvent p thread access ∈ (witnessExecution p profile initial xs alpha beta).threadEvents thread := by
    rw [witness_thread_events p profile initial xs alpha beta pre thread]
    simp [ThreadData.events,witnessData,hi,access]
  have he:=raw_event_in_observed p profile initial (witnessObserved p profile initial xs alpha beta pre) _
    (((witnessExecution p profile initial xs alpha beta).event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  refine ⟨outputOperation p thread access,?_,access,rfl,access.footprint.byteAt j,
    MemoryAccess.atAddress_byteAt access j,
    buffer_byte_resolves p initial xs alpha beta pre .y ⟨index p thread,hi⟩
      (alpha*xs ⟨index p thread,hi⟩+beta) j⟩
  change (witnessObserved p profile initial xs alpha beta pre).events[id]?.bind Event.memory?=_
  rw [hid];rfl
#print axioms witness_memory_cases
#print axioms witness_parameter_payload
#print axioms witness_parameter_read_initial
#print axioms witness_store_event


theorem witness_output_byte_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (i : Fin p.n.toNat) (j : Fin 4) :
    ∃ id,((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).toByteGraph.writes
      id ⟨1,4*i.val+j.val⟩ (realBytes .f32 (alpha*xs i+beta) j) := by
  have hblock : 0<p.block:=pre.geometry.2.2.2.1
  let thread:=outputThread p hblock pre.coverage i
  have hindex : index p thread=i.val:=output_thread_index p hblock pre.coverage i
  have hi : index p thread<p.n.toNat := by rw [hindex];exact i.isLt
  obtain ⟨id,he,hbytes⟩:=witness_store_event p profile initial xs alpha beta pre rf co sc thread hi
  have hw:=hbytes j
  have hfin : (⟨index p thread,hi⟩ : Fin p.n.toNat)=i:=Fin.ext hindex
  rw [hfin] at hw
  exact ⟨id,by simpa only [hindex] using hw⟩

theorem witness_read_source_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).toByteGraph.reads id byte value) :
    (value=initial byte ∧ byte.allocation≠1) ∨
      ∃ write,((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).toByteGraph.writes write byte value := by
  obtain ⟨op,hm,access,hr,hphysical⟩:=h
  change ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory (initial:=initial) p).layout byte value at hphysical
  rcases witness_memory_cases p profile initial xs alpha beta pre rf co sc id op hm with
    ⟨thread,slot,rfl⟩ | ⟨thread,hi,rfl⟩ | ⟨thread,hi,rfl⟩ | ⟨site,hs,rfl⟩
  · cases hr
    have hb:=witness_parameter_read_initial p initial xs alpha beta pre slot byte value hphysical
    exact Or.inl ⟨hb.2,by rw [hb.1];decide⟩
  · cases hr
    obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial xs alpha beta pre .x
      ⟨index p thread,hi⟩ (xs ⟨index p thread,hi⟩) byte value hphysical
    left
    rw [hbyte,hvalue]
    exact ⟨(pre.inputX ⟨index p thread,hi⟩ j).symm,by change 0≠1;decide⟩
  · cases hr
  · cases hr
    have hb:=observer_access_physical_unique (memory (initial:=initial) p).layout site
      (resultMemory p initial xs alpha beta site.physical) byte value
      ((observationDomain p initial xs alpha beta pre).resolved site hs) hphysical
    rcases hb with ⟨rfl,rfl⟩
    obtain ⟨⟨buffer,delta⟩,hpair,rfl⟩:=List.mem_map.mp hs
    cases buffer with
    | x=>left;simp [resultMemory,observationSite,allocation]
    | y=>
      right
      let i : Fin p.n.toNat:=⟨delta.val/4,by have hd:=delta.isLt;omega⟩
      let j : Fin 4:=⟨delta.val%4,by omega⟩
      obtain ⟨write,hw⟩:=witness_output_byte_written p profile initial xs alpha beta pre rf co sc i j
      have hoff : 4*i.val+j.val=delta.val := by
        dsimp [i,j]
        simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div delta.val 4
      have hvalue : resultMemory p initial xs alpha beta (observationSite p (.y,delta)).physical=
          realBytes .f32 (alpha*xs i+beta) j := by
        simp [resultMemory,observationSite,allocation,delta.isLt,i,j]
        rfl
      refine ⟨write,?_⟩
      rw [hvalue]
      simpa only [observationSite,allocation,hoff] using hw
#print axioms witness_output_byte_written
#print axioms witness_read_source_value


section WitnessRelations
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
local notation "observation" => witnessObserved p profile initial xs alpha beta pre
local notation "baseGraph" => ObservedExecution.toGraph (witnessObserved p profile initial xs alpha beta pre) (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)

noncomputable def selectedSource (byte : PhysicalByte) : WriteSource := by
  classical
  exact if h : ∃ id value,(baseGraph).toByteGraph.writes id byte value then .event (Classical.choose h)
  else .initial

theorem selected_source_exists (byte : PhysicalByte) :
    (baseGraph).toByteGraph.sourceExists byte (selectedSource p profile initial xs alpha beta pre byte) := by
  unfold selectedSource
  split
  · rename_i h
    exact Classical.choose_spec h
  · exact ⟨initial byte,rfl⟩

theorem selected_source_of_write (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (hwrite : (baseGraph).toByteGraph.writes id byte value) :
    selectedSource p profile initial xs alpha beta pre byte=.event id := by
  unfold selectedSource
  split
  · rename_i h
    obtain ⟨written,hw⟩:=Classical.choose_spec h
    have heq:=(witness_writes_unique p profile initial xs alpha beta pre _ _ _
      (Classical.choose h) id byte written value hw hwrite).1
    exact congrArg WriteSource.event heq
  · rename_i h
    exact False.elim (h ⟨id,value,hwrite⟩)

noncomputable def witnessRF (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop :=
  source=selectedSource p profile initial xs alpha beta pre byte ∧
    (baseGraph).toByteGraph.readsByte read byte
noncomputable def witnessCO (byte : PhysicalByte) (source target : WriteSource) : Prop :=
  source=.initial ∧ ∃ id value,target=.event id ∧ (baseGraph).toByteGraph.writes id byte value

local notation "graph" => ObservedExecution.toGraph (witnessObserved p profile initial xs alpha beta pre) (witnessRF p profile initial xs alpha beta pre)
  (witnessCO p profile initial xs alpha beta pre) (fun _ _=>False)

theorem witness_read_source_law (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ReadSourceLaw po cause := by
  intro read byte hr _
  refine ⟨selectedSource p profile initial xs alpha beta pre byte,
    selected_source_exists p profile initial xs alpha beta pre byte,⟨rfl,hr⟩,?_⟩
  intro other hother
  exact hother.1

theorem witness_value_agreement (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ValueAgreement po cause := by
  intro read byte source value hread _ hrf
  have hs : source=selectedSource p profile initial xs alpha beta pre byte:=hrf.1
  rw [hs]
  cases hselected : selectedSource p profile initial xs alpha beta pre byte with
  | initial=>
    rcases witness_read_source_value p profile initial xs alpha beta pre _ _ _ read byte value hread with
      ⟨hvalue,hallocation⟩ | ⟨write,hwrite⟩
    · exact hvalue.symm
    · have he:=selected_source_of_write p profile initial xs alpha beta pre write byte value hwrite
      rw [hselected] at he
      cases he
  | event write=>
    have hexists:=selected_source_exists p profile initial xs alpha beta pre byte
    rw [hselected] at hexists
    obtain ⟨written,hwrite⟩:=hexists
    rcases witness_read_source_value p profile initial xs alpha beta pre _ _ _ read byte value hread with
      ⟨hvalue,hallocation⟩ | ⟨other,hother⟩
    · obtain ⟨thread,hi,j,he,hbyte,hv⟩:=witness_write_cases p profile initial xs alpha beta pre _ _ _
        write byte written hwrite
      have hb : byte.allocation=1:=congrArg PhysicalByte.allocation hbyte
      exact False.elim (hallocation hb)
    · have hvalue:=(witness_writes_unique p profile initial xs alpha beta pre _ _ _
        write other byte written value hwrite hother).2
      rw [←hvalue]
      exact hwrite

theorem witness_rf_endpoints : (graph).rfEndpoints := by
  intro byte source read hrf
  refine ⟨hrf.2,?_⟩
  rw [hrf.1]
  exact selected_source_exists p profile initial xs alpha beta pre byte

theorem witness_co_endpoints : (graph).coEndpoints := by
  rintro byte source target ⟨rfl,id,value,rfl,hw⟩
  exact ⟨⟨initial byte,rfl⟩,⟨value,hw⟩⟩

theorem witness_coherence_structure : (graph).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro byte source ⟨rfl,id,value,he,hw⟩
    cases he
  · rintro byte source middle target ⟨rfl,id,value,rfl,hw⟩ hnext
    cases hnext.1
  · exact witness_co_endpoints p profile initial xs alpha beta pre
  · intro byte write value hw
    exact ⟨rfl,write,value,rfl,hw⟩

#print axioms selected_source_exists
#print axioms selected_source_of_write
#print axioms witness_read_source_law
#print axioms witness_value_agreement
#print axioms witness_rf_endpoints
#print axioms witness_co_endpoints
#print axioms witness_coherence_structure
end WitnessRelations


theorem data_event_origin_program (p : Params) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (event : Event SymbolicByte) (he : event ∈ d.events p thread) :
    ∃ point,event.origin=.program point := by
  simp only [ThreadData.events,List.mem_append,List.mem_singleton] at he
  rcases he with ((hstart | hpar)|hactive)|hexit
  · subst event;exact ⟨_,rfl⟩
  · obtain ⟨slot,hs,rfl⟩:=List.mem_map.mp hpar
    exact ⟨_,rfl⟩
  · cases ho : d.outcome with
    | inactive=>simp [ho] at hactive
    | active x read write=>
      simp only [ho,List.mem_cons,List.not_mem_nil,or_false] at hactive
      rcases hactive with rfl | rfl <;> exact ⟨_,rfl⟩
  · subst event;exact ⟨_,rfl⟩

theorem witness_event_position (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).event? id=some event) :
    (id=0 ∧ event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩) ∨
    (0 < id ∧ id < 1+(witnessExecution p profile initial xs alpha beta).events.length ∧
      ∃ point,event.origin=.program point) ∨
    (id=1+(witnessExecution p profile initial xs alpha beta).events.length ∧
      event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩) ∨
    (1+(witnessExecution p profile initial xs alpha beta).events.length < id ∧
      ∃ site ∈ observationSites p,event=
        observerEvent (geometry p).launch site (resultMemory p initial xs alpha beta site.physical)) := by
  let e:=witnessObserved p profile initial xs alpha beta pre
  have hes : e.events=
      ⟨.boundary (geometry p).launch,.boundary .kernelStart⟩::
        (e.execution.events++⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩::e.observerEvents) := by
    simp [ObservedExecution.events,List.append_assoc,e,kernel]
  change e.events[id]?=some event at he
  rw [hes] at he
  cases id with
  | zero=>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at he
    exact Or.inl ⟨rfl,he.symm⟩
  | succ n=>
    simp only [List.getElem?_cons_succ] at he
    by_cases hn : n<e.execution.events.length
    · simp only [List.getElem?_append,hn,↓reduceIte] at he
      have hm:=List.mem_of_getElem? he
      obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hm
      change event ∈ (witnessExecution p profile initial xs alpha beta).threadEvents thread at ht
      rw [witness_thread_events p profile initial xs alpha beta pre thread] at ht
      exact Or.inr (Or.inl ⟨by omega,by change n+1<1+e.execution.events.length;omega,
        data_event_origin_program p thread _ event ht⟩)
    · simp only [List.getElem?_append,hn,↓reduceIte] at he
      by_cases heq : n=e.execution.events.length
      · rw [heq,Nat.sub_self] at he
        simp only [List.getElem?_cons_zero,Option.some.injEq] at he
        exact Or.inr (Or.inr (Or.inl ⟨by change n+1=1+e.execution.events.length;omega,he.symm⟩))
      · have hsub : n-e.execution.events.length=(n-e.execution.events.length-1)+1:=by omega
        rw [hsub] at he
        simp only [List.getElem?_cons_succ] at he
        obtain ⟨site,hs,hevent⟩:=List.mem_map.mp (List.mem_of_getElem? he)
        refine Or.inr (Or.inr (Or.inr ⟨?_,site,hs,hevent.symm⟩))
        change 1+e.execution.events.length<n+1
        omega
#print axioms witness_event_position


section WitnessPositions
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial xs alpha beta pre) rf co sc
local notation "ending" => 1+List.length (ExecutionCandidate.events (witnessExecution p profile initial xs alpha beta))

theorem witness_program_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (point : ProgramPoint) (hp : event.origin=.program point) : 0 < id ∧ id < ending := by
  rcases witness_event_position p profile initial xs alpha beta pre rf co sc id event he with
    ⟨_,rfl⟩ | ⟨hpos,hbound,hpoint⟩ | ⟨_,rfl⟩ | ⟨_,site,hs,rfl⟩
  · cases hp
  · exact ⟨hpos,hbound⟩
  · cases hp
  · cases hp

theorem witness_end_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (ho : event.origin=.boundary launch) (hk : event.kind=.boundary .kernelEnd) :
    id=ending := by
  rcases witness_event_position p profile initial xs alpha beta pre rf co sc id event he with
    ⟨_,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨hpos,rfl⟩ | ⟨_,site,hs,rfl⟩
  · cases hk
  · rw [hpoint] at ho;cases ho
  · exact hpos
  · cases ho

theorem witness_start_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (ho : event.origin=.boundary launch) (hk : event.kind=.boundary .kernelStart) :
    id=0 := by
  rcases witness_event_position p profile initial xs alpha beta pre rf co sc id event he with
    ⟨hpos,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨_,rfl⟩ | ⟨_,site,hs,rfl⟩
  · exact hpos
  · rw [hpoint] at ho;cases ho
  · cases hk
  · cases ho

theorem witness_observer_position (id : Nat) (event : Event SymbolicByte) (he : (g).event? id=some event)
    (launch : LaunchId) (address : ByteAddress) (ho : event.origin=.observer launch address) :
    ending < id := by
  rcases witness_event_position p profile initial xs alpha beta pre rf co sc id event he with
    ⟨_,rfl⟩ | ⟨_,_,point,hpoint⟩ | ⟨_,rfl⟩ | ⟨hpos,site,hs,rfl⟩
  · cases ho
  · rw [hpoint] at ho;cases ho
  · cases ho
  · exact hpos

theorem witness_completion_forward (x y : Nat) (h : (g).completionSW x y) : x<y := by
  rcases h with
    ⟨a,b,point,launch,ha,hb,hao,hak,hbo,hbk,hlaunch⟩ |
    ⟨a,b,launch,address,ha,hb,hao,hak,hbo,hbm⟩ |
    ⟨a,b,point,launch,ha,hb,hao,hak,hbo,hbk,hlaunch⟩ |
    ⟨a,b,thread,instruction,agent,slot,launch,ha,hb,hao,hbo,hbk,hlaunch⟩
  · have hx:=witness_program_position p profile initial xs alpha beta pre rf co sc x a ha point hao
    have hy:=witness_end_position p profile initial xs alpha beta pre rf co sc y b hb launch hbo hbk
    omega
  · have hx:=witness_end_position p profile initial xs alpha beta pre rf co sc x a ha launch hao hak
    have hy:=witness_observer_position p profile initial xs alpha beta pre rf co sc y b hb launch address hbo
    omega
  · have hx:=witness_start_position p profile initial xs alpha beta pre rf co sc x a ha launch hao hak
    have hy:=witness_program_position p profile initial xs alpha beta pre rf co sc y b hb point hbo
    omega
  · have hp:=(witness_event_basic p profile initial xs alpha beta pre rf co sc x a ha).1
    simp [PlainEvent,hao] at hp
end WitnessPositions
#print axioms witness_completion_forward

theorem witness_read_is_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).toByteGraph.reads id byte value)
    (hb : byte.allocation=1) :
    ∃ site ∈ observationSites p,
      ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial xs alpha beta site.physical)) := by
  obtain ⟨op,hm,access,hr,hphysical⟩:=h
  change ((witnessObserved p profile initial xs alpha beta pre).toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory (initial:=initial) p).layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial (witnessObserved p profile initial xs alpha beta pre)
    (witness_execution_complete p profile initial xs alpha beta pre) rf co sc id op hm with
      ⟨thread,slot,answer,rfl⟩ |
      ⟨thread,d,hd,ha,hfinal,x,read,write,ho,hkind⟩ |
      ⟨site,hs,rfl,hevent⟩
  · cases hr
    have hparam:=parameter_access_allocation (initial:=initial) p thread slot answer byte value hphysical
    omega
  · obtain ⟨hi,hread,hwrite⟩:=witness_any_active_accesses p initial xs alpha beta pre thread d hd ha x read write ho
    rcases hkind with ⟨rfl,hevent⟩ | ⟨rfl,hevent⟩
    · cases hr
      rw [hread] at hphysical
      obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial xs alpha beta pre .x
        ⟨index p thread,hi⟩ x byte value hphysical
      have halloc : byte.allocation=0:=congrArg PhysicalByte.allocation hbyte
      omega
    · cases hr
  · exact ⟨site,hs,hevent⟩
#print axioms witness_read_is_observer


noncomputable def relationWitness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) : ConsistencyWitness :=
  { rf:=witnessRF p profile initial xs alpha beta pre
    co:=witnessCO p profile initial xs alpha beta pre
    sc:=fun _ _=>False
    barriers:=⟨fun _=>0⟩
    mbarriers:=ExecutionGraph.emptyMBarrierMatching
    shuffles:=⟨fun _=>0⟩
    mma:=⟨fun _=>0⟩
    ldMatrix:=⟨fun _=>0⟩
    wgmma:=⟨fun _=>0⟩
    wgmmaControls:=⟨fun _=>0⟩ }

noncomputable def witnessGraph (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) :
    ExecutionGraph SymbolicByte :=
  (relationWitness p profile initial xs alpha beta pre).graph
    (witnessObserved p profile initial xs alpha beta pre)

section WitnessMemory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
local notation "rwitness" => relationWitness p profile initial xs alpha beta pre
local notation "observation" => witnessObserved p profile initial xs alpha beta pre
local notation "graph" => witnessGraph p profile initial xs alpha beta pre
local notation "baseGraph" => ObservedExecution.toGraph (witnessObserved p profile initial xs alpha beta pre)
  (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)


theorem witness_reads_same_endpoints (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (graph).toByteGraph.reads id byte value ↔ (baseGraph).toByteGraph.reads id byte value := Iff.rfl
theorem witness_writes_same_endpoints (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (graph).toByteGraph.writes id byte value ↔ (baseGraph).toByteGraph.writes id byte value := Iff.rfl

theorem witness_plain_events : (graph).PlainEvents :=
  fun id event he=>(witness_event_basic p profile initial xs alpha beta pre
    (rwitness).rf (rwitness).co (rwitness).sc id event he).1
theorem witness_ownership : (graph).eventOwnership :=
  fun id event he=>(witness_event_basic p profile initial xs alpha beta pre
    (rwitness).rf (rwitness).co (rwitness).sc id event he).2.1
theorem witness_no_release (id : Nat) (event : Event SymbolicByte) (he : (graph).event? id=some event) :
    event.hasRelease=false :=
  (witness_event_basic p profile initial xs alpha beta pre
    (rwitness).rf (rwitness).co (rwitness).sc id event he).2.2

theorem witness_rf_event_forward (byte : PhysicalByte) (write read : Nat)
    (h : (graph).rf byte (.event write) read) : write<read := by
  have hs : WriteSource.event write=selectedSource p profile initial xs alpha beta pre byte:=h.1
  have hexists:=selected_source_exists p profile initial xs alpha beta pre byte
  rw [←hs] at hexists
  obtain ⟨written,hwrite⟩:=hexists
  obtain ⟨thread,hi,j,hevent,hbyte,hvalue⟩:=witness_write_cases p profile initial xs alpha beta pre
    (rwitness).rf (rwitness).co (rwitness).sc write byte written hwrite
  have hb : byte.allocation=1:=congrArg PhysicalByte.allocation hbyte
  obtain ⟨value,hread⟩:=h.2
  obtain ⟨site,hsite,hobserver⟩:=witness_read_is_observer p profile initial xs alpha beta pre
    (rwitness).rf (rwitness).co (rwitness).sc read byte value hread hb
  have hwpos:=witness_program_position p profile initial xs alpha beta pre
    (rwitness).rf (rwitness).co (rwitness).sc write _ hevent
    ⟨(geometry p).threadId thread,17,0,0⟩ rfl
  have hrpos:=witness_observer_position p profile initial xs alpha beta pre
    (rwitness).rf (rwitness).co (rwitness).sc read _ hobserver
    (geometry p).launch site.address rfl
  omega

theorem witness_from_read_empty (byte : PhysicalByte) (read write : Nat)
    (h : (graph).toByteGraph.fr byte read write) : False := by
  obtain ⟨source,hrf,hco⟩:=h
  obtain ⟨hsource,id,value,htarget,hwrite⟩:=hco
  subst source
  have hs:=selected_source_of_write p profile initial xs alpha beta pre id byte value hwrite
  have he : WriteSource.initial=.event id:=hrf.1.trans hs
  cases he

theorem witness_single_copy : (graph).toByteGraph.SingleCopyAtomicity (graph).po := by
  rintro read write byte other source _ _ ⟨value,hw⟩ _ ⟨rfl,actual,written,heq,hwrite⟩ hrf
  have hs:=selected_source_of_write p profile initial xs alpha beta pre actual other written hwrite
  have he : WriteSource.initial=.event actual:=hrf.1.trans hs
  cases he

theorem witness_rmw_atomicity : (graph).toByteGraph.RMWAtomicity (graph).po := by
  intro atom write byte other source _ _ _ _ hco
  cases hco.1

theorem witness_co_comparability : (graph).toByteGraph.CoherenceComparability (graph).po := by
  intro byte x y vx vy hne hx hy _
  exact False.elim (hne (witness_writes_unique p profile initial xs alpha beta pre
    (rwitness).rf (rwitness).co (rwitness).sc x y byte vx vy hx hy).1)

theorem witness_co_races (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.CoherenceRaceFreedom (graph).po cause := by
  intro byte x y _
  constructor <;> intro h <;> cases h.1

theorem witness_communication_forward (x y : Nat) (h : (graph).toByteGraph.communication x y) : x<y := by
  obtain ⟨byte,h⟩:=h
  rcases h with hr | hc | hf
  · exact witness_rf_event_forward p profile initial xs alpha beta pre byte x y hr
  · cases hc.1
  · exact False.elim (witness_from_read_empty p profile initial xs alpha beta pre byte x y hf.2)

theorem witness_sc_per_location : (graph).toByteGraph.SCPerLocation (graph).po := by
  intro slice _ id hpath
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r:=fun x y : Nat=>x<y) (fun {_ _ _} h k=>Nat.lt_trans h k)
  apply Rel.tc_mono (s:=fun x y : Nat=>x<y) _ hpath
  rintro x y ⟨_,h,_⟩
  rcases h with hpo | ⟨_,hc⟩
  · exact witness_po_forward p profile initial xs alpha beta pre
      (rwitness).rf (rwitness).co (rwitness).sc x y hpo
  · exact witness_communication_forward p profile initial xs alpha beta pre x y hc

theorem witness_cause_forward (byte : PhysicalByte) (x y : Nat)
    (h : (graph).wgmmaAwareCause (rwitness).barriers (rwitness).mbarriers byte x y) : x<y := by
  exact ExecutionGraph.PlainEvents.cause_forward (graph)
    (witness_plain_events p profile initial xs alpha beta pre)
    (witness_no_release p profile initial xs alpha beta pre)
    (fun _ _ h=>h)
    (witness_po_forward p profile initial xs alpha beta pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_completion_forward p profile initial xs alpha beta pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_rf_event_forward p profile initial xs alpha beta pre)
    (rwitness).barriers (rwitness).mbarriers byte x y h

theorem witness_coherence_axiom : (graph).toByteGraph.CoherenceAxiom ((rwitness).cause (observation)) := by
  intro x y byte vx vy hx hy hc
  have heq:=(witness_writes_unique p profile initial xs alpha beta pre
    (rwitness).rf (rwitness).co (rwitness).sc x y byte vx vy hx hy).1
  have hlt:=witness_cause_forward p profile initial xs alpha beta pre byte x y hc
  omega

theorem witness_read_before_write : (graph).toByteGraph.CausalityReadBeforeWrite ((rwitness).cause (observation)) := by
  intro read write byte _ _ hc hrf
  have hf:=witness_cause_forward p profile initial xs alpha beta pre byte read write hc
  have hb:=witness_rf_event_forward p profile initial xs alpha beta pre byte write read hrf
  omega

theorem witness_write_before_read : (graph).toByteGraph.CausalityWriteBeforeRead ((rwitness).cause (observation)) := by
  rintro write read byte source value hw _ _ ⟨rfl,actual,written,heq,hwrite⟩ hrf
  have hs:=selected_source_of_write p profile initial xs alpha beta pre actual byte written hwrite
  have he : WriteSource.initial=.event actual:=hrf.1.trans hs
  cases he

theorem witness_memory_axioms : (graph).toByteGraph.MemoryAxioms (graph).po ((rwitness).cause (observation)) := by
  intro _
  exact ⟨witness_read_source_law p profile initial xs alpha beta pre _ _,
    witness_value_agreement p profile initial xs alpha beta pre _ _,
    witness_coherence_structure p profile initial xs alpha beta pre,
    witness_co_comparability p profile initial xs alpha beta pre,
    witness_co_races p profile initial xs alpha beta pre _,
    witness_coherence_axiom p profile initial xs alpha beta pre,
    witness_single_copy p profile initial xs alpha beta pre,
    witness_rmw_atomicity p profile initial xs alpha beta pre,
    witness_sc_per_location p profile initial xs alpha beta pre,
    witness_read_before_write p profile initial xs alpha beta pre,
    witness_write_before_read p profile initial xs alpha beta pre⟩

#print axioms witness_rf_event_forward
#print axioms witness_cause_forward
#print axioms witness_memory_axioms
end WitnessMemory


section WitnessClosure
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
local notation "rwitness" => relationWitness p profile initial xs alpha beta pre
local notation "observation" => witnessObserved p profile initial xs alpha beta pre
local notation "graph" => witnessGraph p profile initial xs alpha beta pre

theorem witness_sc_structure : (graph).SCStructure := by
  have plain:=witness_plain_events p profile initial xs alpha beta pre
  have noSC : ∀ id,¬(graph).isSC id := by
    rintro id ⟨event,he,scope,hkind⟩
    have hp:=plain id event he
    simp [PlainEvent,hkind] at hp
  refine ⟨?_,?_,?_⟩
  · have hempty : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat=>False) x y := by
      intro x y h
      induction h with
      | edge h=>cases h
      | tail _ h _=>cases h
    exact fun id h=>hempty id id h
  · intro x y h;cases h
  · intro x y _ hx _ _
    exact False.elim (noSC x hx)

theorem all_candidate_constraints : CandidateConstraints (observation) (rwitness) := by
  have plain:=witness_plain_events p profile initial xs alpha beta pre
  refine
    { hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead (graph) plain)
      faultFree:=ExecutionCandidate.complete_faultFree _
        (witness_execution_complete p profile initial xs alpha beta pre)
      ownership:=witness_ownership p profile initial xs alpha beta pre
      programPoints:=witness_program_points_unique p profile initial xs alpha beta pre
        (rwitness).rf (rwitness).co (rwitness).sc
      asyncIdentities:=ExecutionGraph.PlainEvents.async_identities (graph) plain
      asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique (graph) plain
      readsFromEndpoints:=witness_rf_endpoints p profile initial xs alpha beta pre
      coherenceEndpoints:=witness_co_endpoints p profile initial xs alpha beta pre
      scStructure:=witness_sc_structure p profile initial xs alpha beta pre
      proxyFenceForms:=?_
      fullBarrierArrivals:=?_
      fullBarrierReturns:=?_
      barriers:=ExecutionGraph.PlainEvents.barriers (graph) plain (geometry p) (rwitness).barriers
      mbarriers:=ExecutionGraph.PlainEvents.mbarriers (graph) plain
      mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization ((rwitness).base (observation))
      bulkCompletion:=ExecutionGraph.PlainEvents.bulk_completion (graph) plain
      copyMBarrierCompletion:=ExecutionGraph.PlainEvents.copy_mbarrier_completion (graph) plain
      shuffles:=ExecutionGraph.PlainEvents.shuffles (graph) plain (geometry p) (rwitness).shuffles
      mma:=ExecutionGraph.PlainEvents.mma (graph) plain (geometry p) (rwitness).mma
      ldMatrix:=ExecutionGraph.PlainEvents.ldMatrix (graph) plain (geometry p) (rwitness).ldMatrix
      wgmma:=ExecutionGraph.PlainEvents.wgmma (graph) plain (observation).execution
        (rwitness).wgmma (rwitness).wgmmaControls ((rwitness).cause (observation))
      memory:=witness_memory_axioms p profile initial xs alpha beta pre }
  · intro id point fence h
    change (graph).proxyFence? id=some (point,fence) at h
    rw [ExecutionGraph.PlainEvents.no_proxyFence (graph) plain] at h
    cases h
  · intro id point use h
    change (graph).barrierArrival? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierArrival (graph) plain] at h
    cases h
  · intro id point use h
    change (graph).barrierReturn? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierReturn (graph) plain] at h
    cases h

include pre in
theorem joint_nonvacuity :
    ∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete :=
  ⟨observation,
    ⟨kernel_admitted p profile initial xs alpha beta pre,
      ⟨rwitness,all_candidate_constraints p profile initial xs alpha beta pre⟩⟩,
    witness_execution_complete p profile initial xs alpha beta pre⟩

include pre in
theorem correctness_and_nonvacuity :
    (∀ e : ObservedExecution (kernel p profile initial),
      Consistent e → e.execution.Complete → Post p xs alpha beta e.observe) ∧
    (∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete) :=
  ⟨fun e hcons hcomplete=>universal_correctness p profile initial xs alpha beta pre e hcons hcomplete,
    joint_nonvacuity p profile initial xs alpha beta pre⟩
end WitnessClosure
#print axioms witness_sc_structure
#print axioms all_candidate_constraints
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity


#print axioms observation_pair_mem
#print axioms observation_physical_injective
#print axioms data_events_basic
#print axioms witness_event_partition
#print axioms data_event_origin_program
#print axioms witness_program_position
#print axioms witness_end_position
#print axioms witness_start_position
#print axioms witness_observer_position
#print axioms witness_reads_same_endpoints
#print axioms witness_writes_same_endpoints
#print axioms witness_plain_events
#print axioms witness_ownership
#print axioms witness_no_release
#print axioms witness_from_read_empty
#print axioms witness_single_copy
#print axioms witness_rmw_atomicity
#print axioms witness_co_comparability
#print axioms witness_co_races
#print axioms witness_communication_forward
#print axioms witness_sc_per_location
#print axioms witness_coherence_axiom
#print axioms witness_read_before_write
#print axioms witness_write_before_read
end Elementwise
