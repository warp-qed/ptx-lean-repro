import Frontend.NativeFloatBufferRules
import Kernels.MoEPipeline.StageSpecificationsProof
namespace MoEPipeline.NativeInput
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Only external inputs;no Route,E0,E1 or finalY buffer is supplied. -/
inductive InputBuffer where
  | score (which : Fin 2) | tokens | weight (expert : Fin 2)
  deriving DecidableEq, Fintype

def inputBuffers : List InputBuffer:=[.score 0,.score 1,.tokens,.weight 0,.weight 1]
def arenaBuffer : InputBuffer → Buffer
  | .score e=>⟨e.val,by have :=e.isLt;omega⟩
  | .tokens=>3
  | .weight e=>⟨4+e.val,by have :=e.isLt;omega⟩
def allocation (buffer : InputBuffer) : Nat:=MoEPipeline.allocation (arenaBuffer buffer)

theorem allocation_injective : Function.Injective allocation := by decide

def count (cfg : Config) : InputBuffer → Nat
  | .score _=>cfg.arena.n.toNat
  | .tokens=>cfg.arena.n.toNat*cfg.arena.d.toNat
  | .weight _=>cfg.arena.d.toNat*cfg.arena.h.toNat

structure Inputs (cfg : Config) where
  words : (buffer : InputBuffer) → Fin (count cfg buffer) → BitVec 32
  values : (buffer : InputBuffer) → Fin (count cfg buffer) → ℚ

def Inputs.Valid {cfg : Config} (data : Inputs cfg) : Prop:=
  ∀ buffer i,NativeFloatInput.decodeFinite .f32 (data.words buffer i)=some (data.values buffer i)

def inputMemory (cfg : Config) : MemoryEnvironment:=MoEExperts.memory (expertParams cfg)
def inputBuffer (cfg : Config) (data : Inputs cfg) (buffer : InputBuffer) : Source.NativeGlobalBuffer:=
  Source.nativeFloatArrayBuffer (cfg.arena.pointer (arenaBuffer buffer)) .f32 _ (data.words buffer)
def inputValues (cfg : Config) (data : Inputs cfg) (buffer : InputBuffer) : List SymbolicByte:=
  Source.nativeFloatArrayValues .f32 _ (data.values buffer)
def bufferWrites (cfg : Config) (data : Inputs cfg) (buffer : InputBuffer) : List (PhysicalByte × SymbolicByte):=
  List.ofFn fun i : Fin (inputValues cfg data buffer).length=>
    (⟨allocation buffer,i.val⟩,(inputValues cfg data buffer)[i.val])
def inputWrites (cfg : Config) (data : Inputs cfg) : List (PhysicalByte × SymbolicByte):=
  inputBuffers.flatMap (bufferWrites cfg data)
def initial (cfg : Config) (data : Inputs cfg) (other : InitialMemory) : InitialMemory:=fun byte=>
  (((inputWrites cfg data).find? (fun item=>item.1==byte)).map Prod.snd).getD (other byte)

theorem input_values_length (cfg : Config) (data : Inputs cfg) (buffer : InputBuffer) :
    (inputValues cfg data buffer).length=4*count cfg buffer :=
  Source.nativeFloatArrayValues_length .f32 _ _

theorem input_extent (cfg : Config) (buffer : InputBuffer) :
    cfg.arena.byteLength (arenaBuffer buffer)=4*count cfg buffer := by
  cases buffer with
  | score e=>fin_cases e <;> rfl
  | tokens=>simp [arenaBuffer,count,Arena.byteLength,Nat.mul_assoc]
  | weight e=>fin_cases e <;> simp [arenaBuffer,count,Arena.byteLength,Nat.mul_assoc]

theorem native_buffer_writes (cfg : Config) (data : Inputs cfg) (valid : data.Valid)
    (arenaValid : cfg.arena.Valid) (buffer : InputBuffer) :
    Source.nativeGlobalBufferWrites (inputMemory cfg) cfg.arena.device (inputBuffer cfg data buffer)=
      .ok (bufferWrites cfg data buffer) := by
  apply Source.nativeGlobalBufferWrites_of_normalized (inputMemory cfg) cfg.arena.device
    (inputBuffer cfg data buffer) (inputValues cfg data buffer) (fun i=>⟨allocation buffer,i.val⟩)
    (Source.nativeFloatArrayBuffer_normalized _ .f32 _ _ _ (valid buffer))
  · have bound:=arenaValid.noWrap (arenaBuffer buffer)
    change (cfg.arena.pointer (arenaBuffer buffer)).toNat+
      (Source.nativeFloatArrayBytes .f32 (count cfg buffer) (data.words buffer)).length≤2^64
    rw [Source.nativeFloatArrayBytes_length .f32 (count cfg buffer) (data.words buffer)]
    simpa only [input_extent,FloatFormat.bytes] using bound
  · intro i
    have inside : i.val<4*count cfg buffer := by simpa only [input_values_length] using i.isLt
    have mapped:=cfg.arena.layout_buffer_byte arenaValid (arenaBuffer buffer) i.val (by rw [input_extent];exact inside)
    simpa [inputMemory,MoEExperts.memory,expertParams,inputBuffer,Source.nativeFloatArrayBuffer,
      allocation,BitVec.ofNat_add] using mapped

theorem buffer_keys_unique (cfg : Config) (data : Inputs cfg) (buffer : InputBuffer) :
    ((bufferWrites cfg data buffer).map Prod.fst).Nodup := by
  simp only [bufferWrites,List.map_ofFn]
  rw [List.ofFn_eq_map]
  exact (List.nodup_finRange _).map (fun i j same=>Fin.ext (congrArg PhysicalByte.offset same))

theorem buffer_keys_separate (cfg : Config) (data : Inputs cfg) (first last : InputBuffer)
    (different : first≠last) (a : PhysicalByte) (ha : a∈(bufferWrites cfg data first).map Prod.fst)
    (b : PhysicalByte) (hb : b∈(bufferWrites cfg data last).map Prod.fst) : a≠b := by
  simp only [bufferWrites,List.map_ofFn,List.mem_ofFn] at ha hb
  obtain ⟨i,left⟩:=ha
  obtain ⟨j,right⟩:=hb
  intro equal
  have allocationSame:=(congrArg PhysicalByte.allocation left).trans
    ((congrArg PhysicalByte.allocation equal).trans (congrArg PhysicalByte.allocation right).symm)
  exact different (allocation_injective allocationSame)

theorem groups_keys_unique (cfg : Config) (data : Inputs cfg) (buffers : List InputBuffer)
    (unique : buffers.Nodup) : ((buffers.flatMap (bufferWrites cfg data)).map Prod.fst).Nodup := by
  induction buffers with
  | nil=>simp
  | cons head tail ih=>
    have pieces:=List.nodup_cons.mp unique
    simp only [List.flatMap_cons,List.map_append]
    apply List.nodup_append.mpr
    refine ⟨buffer_keys_unique cfg data head,ih pieces.2,?_⟩
    intro a ha b hb
    obtain ⟨entry,member,same⟩:=List.mem_map.mp hb
    obtain ⟨buffer,inside,inBuffer⟩:=List.mem_flatMap.mp member
    apply buffer_keys_separate cfg data head buffer (fun equal=>pieces.1 (equal.symm ▸ inside)) a ha b
    exact List.mem_map.mpr ⟨entry,inBuffer,same⟩

theorem native_input_writes (cfg : Config) (data : Inputs cfg) (valid : data.Valid)
    (arenaValid : cfg.arena.Valid) :
    Source.nativeGlobalInputWrites (inputMemory cfg) cfg.arena.device (inputBuffers.map (inputBuffer cfg data))=
      .ok (inputWrites cfg data) := by
  have a:=native_buffer_writes cfg data valid arenaValid (.score 0)
  have b:=native_buffer_writes cfg data valid arenaValid (.score 1)
  have c:=native_buffer_writes cfg data valid arenaValid .tokens
  have d:=native_buffer_writes cfg data valid arenaValid (.weight 0)
  have e:=native_buffer_writes cfg data valid arenaValid (.weight 1)
  have groups : (inputBuffers.map (inputBuffer cfg data)).mapM
      (Source.nativeGlobalBufferWrites (inputMemory cfg) cfg.arena.device)=
      .ok (inputBuffers.map (bufferWrites cfg data)) := by
    simp only [inputBuffers,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,a,b,c,d,e,
      bind,Except.bind,pure,Except.pure]
  have flattened : (inputBuffers.map (bufferWrites cfg data)).flatten=inputWrites cfg data := by
    simp only [inputBuffers,inputWrites,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have distinct : ((inputBuffers.map (bufferWrites cfg data)).flatten.map Prod.fst).Nodup := by
    rw [flattened]
    exact groups_keys_unique cfg data inputBuffers (by decide)
  have actual:=Source.nativeGlobalInputWrites_of_groups (inputMemory cfg) cfg.arena.device _ _ groups distinct
  rw [flattened] at actual
  exact actual

theorem native_inputs_initialized (cfg : Config) (data : Inputs cfg) (valid : data.Valid)
    (arenaValid : cfg.arena.Valid) (other : InitialMemory) :
    Source.initializeNativeGlobalInputs (inputMemory cfg) cfg.arena.device other
      (inputBuffers.map (inputBuffer cfg data))=.ok (initial cfg data other) :=
  Source.initializeNativeGlobalInputs_of_writes _ _ _ _ _ (native_input_writes cfg data valid arenaValid)

def cellIndex {rows cols : Nat} (r : Fin rows) (c : Fin cols) : Fin (rows*cols) :=
  ⟨r.val*cols+c.val,by
    calc r.val*cols+c.val < r.val*cols+cols := Nat.add_lt_add_left c.isLt _
      _ = (r.val+1)*cols := (Nat.succ_mul _ _).symm
      _ ≤ rows*cols := Nat.mul_le_mul_right cols r.isLt⟩

def realScores (cfg : Config) (data : Inputs cfg) (which : Fin 2) : Fin cfg.arena.n.toNat → ℝ:=
  fun i=>(data.values (.score which) i : ℝ)
def realTokens (cfg : Config) (data : Inputs cfg) : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ:=
  fun i k=>(data.values .tokens (cellIndex i k) : ℝ)
def realWeights (cfg : Config) (data : Inputs cfg) : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ:=
  fun e k j=>(data.values (.weight e) (cellIndex k j) : ℝ)

theorem buffer_write_of_at (cfg : Config) (data : Inputs cfg) (buffer : InputBuffer)
    (offset : Nat) (value : SymbolicByte) (atByte : (inputValues cfg data buffer)[offset]?=some value) :
    (⟨allocation buffer,offset⟩,value)∈bufferWrites cfg data buffer := by
  obtain ⟨bound,selected⟩:=List.getElem?_eq_some_iff.mp atByte
  exact List.mem_ofFn.mpr ⟨⟨offset,bound⟩,
    congrArg (fun v=>((⟨allocation buffer,offset⟩ : PhysicalByte),v)) selected⟩

theorem buffer_write_in_inputs (cfg : Config) (data : Inputs cfg) (buffer : InputBuffer)
    (entry : PhysicalByte × SymbolicByte) (member : entry∈bufferWrites cfg data buffer) :
    entry∈inputWrites cfg data := by
  apply List.mem_flatMap.mpr
  refine ⟨buffer,?_,member⟩
  cases buffer with
  | score e=>fin_cases e <;> simp [inputBuffers]
  | tokens=>simp [inputBuffers]
  | weight e=>fin_cases e <;> simp [inputBuffers]

/-- Derive only the original stream-entry InitialSpec. Intermediate route,
expert outputs and final outputs are never supplied by this constructor. -/
theorem original_initial_spec (cfg : Config) (data : Inputs cfg) (valid : data.Valid)
    (arenaValid : cfg.arena.Valid) (other : InitialMemory) :
    InitialSpec cfg (realScores cfg data 0) (realScores cfg data 1) (realTokens cfg data)
      (realWeights cfg data) (initial cfg data other) := by
  have checked:=native_input_writes cfg data valid arenaValid
  have initialized:=native_inputs_initialized cfg data valid arenaValid other
  constructor
  · intro i byte
    have member:=buffer_write_of_at cfg data (.score 0) _ _
      (Source.nativeFloatArrayValues_at .f32 _ (data.values (.score 0)) i byte)
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs cfg data (.score 0) _ member)
  · intro i byte
    have member:=buffer_write_of_at cfg data (.score 1) _ _
      (Source.nativeFloatArrayValues_at .f32 _ (data.values (.score 1)) i byte)
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs cfg data (.score 1) _ member)
  · intro i k byte
    have member:=buffer_write_of_at cfg data .tokens _ _
      (Source.nativeFloatArrayValues_at .f32 _ (data.values .tokens) (cellIndex i k) byte)
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs cfg data .tokens _ member)
  · intro e k j byte
    have member:=buffer_write_of_at cfg data (.weight e) _ _
      (Source.nativeFloatArrayValues_at .f32 _ (data.values (.weight e)) (cellIndex k j) byte)
    have alloc : allocation (.weight e)=5+e.val := by fin_cases e <;> rfl
    rw [←alloc]
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs cfg data (.weight e) _ member)

def inputAllocations : List Nat:=[0,1,4,5,6]
theorem allocation_mem (buffer : InputBuffer) : allocation buffer∈inputAllocations := by
  cases buffer with
  | score e=>fin_cases e <;> decide
  | tokens=>decide
  | weight e=>fin_cases e <;> decide

theorem initial_frame (cfg : Config) (data : Inputs cfg) (valid : data.Valid)
    (arenaValid : cfg.arena.Valid) (other : InitialMemory) (byte : PhysicalByte)
    (outside : byte.allocation∉inputAllocations) : initial cfg data other byte=other byte := by
  have checked:=native_input_writes cfg data valid arenaValid
  have initialized:=native_inputs_initialized cfg data valid arenaValid other
  apply Source.initializeNativeGlobalInputs_frame _ _ _ _ _ _ _ checked initialized
  intro member
  obtain ⟨entry,inside,equal⟩:=List.mem_map.mp member
  obtain ⟨buffer,_,inBuffer⟩:=List.mem_flatMap.mp inside
  obtain ⟨index,chosen⟩:=List.mem_ofFn.mp inBuffer
  have alloc:=(congrArg (fun pair : PhysicalByte × SymbolicByte=>pair.1.allocation) chosen).trans
    (congrArg PhysicalByte.allocation equal)
  exact outside (alloc ▸ allocation_mem buffer)

theorem initial_preserves_intermediates (cfg : Config) (data : Inputs cfg) (valid : data.Valid)
    (arenaValid : cfg.arena.Valid) (other : InitialMemory) (byte : PhysicalByte)
    (intermediate : byte.allocation=2 ∨ byte.allocation=7 ∨ byte.allocation=8 ∨ byte.allocation=9) :
    initial cfg data other byte=other byte := by
  apply initial_frame cfg data valid arenaValid other byte
  rcases intermediate with h | h | h | h <;> simp [h,inputAllocations]

#print axioms native_buffer_writes
#print axioms native_input_writes
#print axioms original_initial_spec
#print axioms initial_frame
#print axioms initial_preserves_intermediates
end
end MoEPipeline.NativeInput
