import Frontend.NativeLaunch
import Kernels.FlashAttention.NativeInputProof
import Kernels.FlashAttention.NativeMatrixProof
namespace FlashAttention.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Exactly the original Pre's allocation/launch obligations;the conditional
nonempty-key requirement and zero-size alignment/disjointness exceptions stay. -/
structure LayoutConditions (p : Params) : Prop where
  geometry : (geometry p).structuralValidity
  rowCoverage : p.m.toNat≤p.gridRows*p.blockRows
  colCoverage : p.d.toNat≤p.gridCols*p.blockCols
  rowNoWrap : p.gridRows*p.blockRows≤2^32
  colNoWrap : p.gridCols*p.blockCols≤2^32
  nonemptyKeys : 0<p.m.toNat*p.d.toNat → 0<p.n.toNat
  aligned : ∀ buffer,0<p.elements buffer → (p.pointer buffer).toNat%4=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.elements buffer≤2^64
  disjoint : ∀ first last,first≠last →
    p.elements first=0 ∨ p.elements last=0 ∨
    (p.pointer first).toNat+4*p.elements first≤(p.pointer last).toNat ∨
    (p.pointer last).toNat+4*p.elements last≤(p.pointer first).toNat

theorem LayoutConditions.of_pre {p : Params} {image : InitialMemory}
    {q : Matrix p.m.toNat p.d.toNat} {k v : Matrix p.n.toNat p.d.toNat} {alpha : ℝ}
    (pre : Pre p image q k v alpha) : LayoutConditions p :=
  ⟨pre.geometry,pre.rowCoverage,pre.colCoverage,pre.rowNoWrap,pre.colNoWrap,
    pre.nonemptyKeys,pre.aligned,pre.noWrap,pre.disjoint⟩

theorem LayoutConditions.pre_for (p : Params) (conditions : LayoutConditions p)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (other : InitialMemory) : Pre p (initialFor p q k v alpha other) q k v alpha :=
  initialFor_pre p q k v alpha other conditions.geometry conditions.rowCoverage conditions.colCoverage
    conditions.rowNoWrap conditions.colNoWrap conditions.nonemptyKeys conditions.aligned conditions.noWrap conditions.disjoint

inductive InputBuffer where
  | q | k | v
  deriving DecidableEq

def toBuffer : InputBuffer → Buffer
  | .q=>.q | .k=>.k | .v=>.v

def inputBuffers : List InputBuffer:=[.q,.k,.v]
def count (p : Params) (buffer : InputBuffer) : Nat:=p.elements (toBuffer buffer)
def inputAllocation (buffer : InputBuffer) : Nat:=FlashAttention.allocation (toBuffer buffer)
theorem allocation_injective : Function.Injective inputAllocation := by
  intro a b equal
  cases a <;> cases b <;> simp_all [inputAllocation,toBuffer,FlashAttention.allocation]
theorem input_allocation_not_parameter (buffer : InputBuffer) : inputAllocation buffer≠4:=by cases buffer <;> decide

structure Inputs (p : Params) where
  words : (buffer : InputBuffer) → Fin (count p buffer) → BitVec 32
  values : (buffer : InputBuffer) → Fin (count p buffer) → ℚ
  scaleWord : BitVec 32
  scale : ℚ

structure Inputs.Valid {p : Params} (data : Inputs p) : Prop where
  arrays : ∀ buffer i,NativeFloatInput.decodeFinite .f32 (data.words buffer i)=some (data.values buffer i)
  scale : NativeFloatInput.decodeFinite .f32 data.scaleWord=some data.scale

def inputBuffer (p : Params) (data : Inputs p) (buffer : InputBuffer) : Source.NativeGlobalBuffer:=
  Source.nativeFloatArrayBuffer (p.pointer (toBuffer buffer)) .f32 _ (data.words buffer)
def inputValues (p : Params) (data : Inputs p) (buffer : InputBuffer) : List SymbolicByte:=
  Source.nativeFloatArrayValues .f32 _ (data.values buffer)
def bufferWrites (p : Params) (data : Inputs p) (buffer : InputBuffer) : List (PhysicalByte × SymbolicByte):=
  List.ofFn fun i : Fin (inputValues p data buffer).length=>
    (⟨inputAllocation buffer,i.val⟩,(inputValues p data buffer)[i.val])
def inputWrites (p : Params) (data : Inputs p) : List (PhysicalByte × SymbolicByte):=
  inputBuffers.flatMap (bufferWrites p data)
def parameterBase (p : Params) (data : Inputs p) (other : InitialMemory) : InitialMemory:=fun byte=>
  if byte.allocation=4 then
    if inside : byte.offset<48 then parameterByte p (NativeInput.desiredAlpha data.scale) ⟨byte.offset,inside⟩
    else other byte
  else other byte
def initial (p : Params) (data : Inputs p) (other : InitialMemory) : InitialMemory:=fun byte=>
  (((inputWrites p data).find? (fun item=>item.1==byte)).map Prod.snd).getD (parameterBase p data other byte)

def realQ (p : Params) (data : Inputs p) : Matrix p.m.toNat p.d.toNat:=
  NativeMatrix.realMatrix _ _ (data.values .q)
def realK (p : Params) (data : Inputs p) : Matrix p.n.toNat p.d.toNat:=
  NativeMatrix.realMatrix _ _ (data.values .k)
def realV (p : Params) (data : Inputs p) : Matrix p.n.toNat p.d.toNat:=
  NativeMatrix.realMatrix _ _ (data.values .v)

theorem input_values_length (p : Params) (data : Inputs p) (buffer : InputBuffer) :
    (inputValues p data buffer).length=4*count p buffer := Source.nativeFloatArrayValues_length .f32 _ _

/-- Global mapping is independent of the entry image. Only the old allocation
lemma's layout part is reused through an auxiliary mathematical zero launch. -/
theorem native_buffer_writes (p : Params) (image : InitialMemory) (conditions : LayoutConditions p)
    (data : Inputs p) (valid : data.Valid) (buffer : InputBuffer) :
    Source.nativeGlobalBufferWrites (memory (initial:=image) p) p.launch.device (inputBuffer p data buffer)=
      .ok (bufferWrites p data buffer) := by
  apply Source.nativeGlobalBufferWrites_of_normalized (memory (initial:=image) p) p.launch.device
    (inputBuffer p data buffer) (inputValues p data buffer) (fun i=>⟨inputAllocation buffer,i.val⟩)
    (Source.nativeFloatArrayBuffer_normalized _ .f32 _ _ _ (valid.arrays buffer))
  · change (p.pointer (toBuffer buffer)).toNat+
      (Source.nativeFloatArrayBytes .f32 (count p buffer) (data.words buffer)).length≤2^64
    rw [Source.nativeFloatArrayBytes_length .f32 (count p buffer) (data.words buffer)]
    exact conditions.noWrap (toBuffer buffer)
  · intro i
    have inside : i.val<4*p.elements (toBuffer buffer) := by simpa only [input_values_length,count] using i.isLt
    let q : Matrix p.m.toNat p.d.toNat:=fun _ _=>0
    let k : Matrix p.n.toNat p.d.toNat:=fun _ _=>0
    have pre:=conditions.pre_for p q k k 0 (fun _=>.bits 0)
    have mapped:=pre_buffer_layout p (initialFor p q k k 0 (fun _=>.bits 0)) q k k 0 pre (toBuffer buffer) i.val inside
    simpa only [memory,inputBuffer,Source.nativeFloatArrayBuffer,inputAllocation,BitVec.ofNat_add,
      BitVec.ofNat_toNat,BitVec.setWidth_eq] using mapped

theorem buffer_keys_unique (p : Params) (data : Inputs p) (buffer : InputBuffer) :
    ((bufferWrites p data buffer).map Prod.fst).Nodup := by
  simp only [bufferWrites,List.map_ofFn]
  rw [List.ofFn_eq_map]
  exact (List.nodup_finRange _).map (fun i j same=>Fin.ext (congrArg PhysicalByte.offset same))

theorem buffer_keys_separate (p : Params) (data : Inputs p) (first last : InputBuffer)
    (different : first≠last) (a : PhysicalByte) (ha : a∈(bufferWrites p data first).map Prod.fst)
    (b : PhysicalByte) (hb : b∈(bufferWrites p data last).map Prod.fst) : a≠b := by
  simp only [bufferWrites,List.map_ofFn,List.mem_ofFn] at ha hb
  obtain ⟨i,left⟩:=ha
  obtain ⟨j,right⟩:=hb
  intro equal
  have allocationSame:=(congrArg PhysicalByte.allocation left).trans
    ((congrArg PhysicalByte.allocation equal).trans (congrArg PhysicalByte.allocation right).symm)
  exact different (allocation_injective allocationSame)

theorem groups_keys_unique (p : Params) (data : Inputs p) (buffers : List InputBuffer)
    (unique : buffers.Nodup) : ((buffers.flatMap (bufferWrites p data)).map Prod.fst).Nodup := by
  induction buffers with
  | nil=>simp
  | cons head tail ih=>
    have pieces:=List.nodup_cons.mp unique
    simp only [List.flatMap_cons,List.map_append]
    apply List.nodup_append.mpr
    refine ⟨buffer_keys_unique p data head,ih pieces.2,?_⟩
    intro a ha b hb
    obtain ⟨entry,member,same⟩:=List.mem_map.mp hb
    obtain ⟨buffer,inside,inBuffer⟩:=List.mem_flatMap.mp member
    apply buffer_keys_separate p data head buffer (fun equal=>pieces.1 (equal.symm ▸ inside)) a ha b
    exact List.mem_map.mpr ⟨entry,inBuffer,same⟩

theorem native_input_writes (p : Params) (image : InitialMemory) (conditions : LayoutConditions p)
    (data : Inputs p) (valid : data.Valid) :
    Source.nativeGlobalInputWrites (memory (initial:=image) p) p.launch.device (inputBuffers.map (inputBuffer p data))=
      .ok (inputWrites p data) := by
  have a:=native_buffer_writes p image conditions data valid .q
  have b:=native_buffer_writes p image conditions data valid .k
  have c:=native_buffer_writes p image conditions data valid .v
  have groups : (inputBuffers.map (inputBuffer p data)).mapM
      (Source.nativeGlobalBufferWrites (memory (initial:=image) p) p.launch.device)=
      .ok (inputBuffers.map (bufferWrites p data)) := by
    simp only [inputBuffers,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,a,b,c,
      bind,Except.bind,pure,Except.pure]
  have flattened : (inputBuffers.map (bufferWrites p data)).flatten=inputWrites p data := by
    simp only [inputBuffers,inputWrites,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have distinct : ((inputBuffers.map (bufferWrites p data)).flatten.map Prod.fst).Nodup := by
    rw [flattened]
    exact groups_keys_unique p data inputBuffers (by decide)
  have actual:=Source.nativeGlobalInputWrites_of_groups (memory (initial:=image) p) p.launch.device _ _ groups distinct
  rw [flattened] at actual
  exact actual

theorem native_inputs_initialized (p : Params) (image : InitialMemory) (conditions : LayoutConditions p)
    (data : Inputs p) (valid : data.Valid) (other : InitialMemory) :
    Source.initializeNativeGlobalInputs (memory (initial:=image) p) p.launch.device (parameterBase p data other)
      (inputBuffers.map (inputBuffer p data))=.ok (initial p data other) :=
  Source.initializeNativeGlobalInputs_of_writes _ _ _ _ _ (native_input_writes p image conditions data valid)

theorem buffer_write_of_at (p : Params) (data : Inputs p) (buffer : InputBuffer)
    (offset : Nat) (value : SymbolicByte) (atByte : (inputValues p data buffer)[offset]?=some value) :
    (⟨inputAllocation buffer,offset⟩,value)∈bufferWrites p data buffer := by
  obtain ⟨bound,selected⟩:=List.getElem?_eq_some_iff.mp atByte
  exact List.mem_ofFn.mpr ⟨⟨offset,bound⟩,
    congrArg (fun v=>((⟨inputAllocation buffer,offset⟩ : PhysicalByte),v)) selected⟩

theorem buffer_write_in_inputs (p : Params) (data : Inputs p) (buffer : InputBuffer)
    (entry : PhysicalByte × SymbolicByte) (member : entry∈bufferWrites p data buffer) :
    entry∈inputWrites p data := by
  apply List.mem_flatMap.mpr
  refine ⟨buffer,?_,member⟩
  cases buffer <;> simp [inputBuffers]

/-- Original Pre derived from actual parameter/Q/K/V normalization,without
expected output,correctOracle,noMixed or untainted assumptions. -/
theorem original_pre_from_native_inputs (p : Params) (conditions : LayoutConditions p)
    (data : Inputs p) (valid : data.Valid) (other : InitialMemory) :
    Pre p (initial p data other) (realQ p data) (realK p data) (realV p data) (NativeInput.desiredAlpha data.scale) := by
  have checked:=native_input_writes p (initial p data other) conditions data valid
  have initialized:=native_inputs_initialized p (initial p data other) conditions data valid other
  refine ⟨conditions.geometry,conditions.rowCoverage,conditions.colCoverage,conditions.rowNoWrap,
    conditions.colNoWrap,conditions.nonemptyKeys,conditions.aligned,conditions.noWrap,conditions.disjoint,?_,?_,?_,?_⟩
  · intro byte
    have outside : (⟨4,byte.val⟩ : PhysicalByte)∉(inputWrites p data).map Prod.fst := by
      intro member
      obtain ⟨entry,inside,equal⟩:=List.mem_map.mp member
      obtain ⟨buffer,_,inBuffer⟩:=List.mem_flatMap.mp inside
      obtain ⟨index,chosen⟩:=List.mem_ofFn.mp inBuffer
      have alloc:=(congrArg (fun pair : PhysicalByte × SymbolicByte=>pair.1.allocation) chosen).trans
        (congrArg PhysicalByte.allocation equal)
      exact input_allocation_not_parameter buffer alloc
    rw [Source.initializeNativeGlobalInputs_frame _ _ _ _ _ _ _ checked initialized outside]
    simp [parameterBase,byte.isLt]
  · intro byte
    have member:=buffer_write_of_at p data .q _ _
      (NativeMatrix.byte_from_flat_values p.m.toNat p.d.toNat (data.values .q) byte)
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs p data .q _ member)
  · intro byte
    have member:=buffer_write_of_at p data .k _ _
      (NativeMatrix.byte_from_flat_values p.n.toNat p.d.toNat (data.values .k) byte)
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs p data .k _ member)
  · intro byte
    have member:=buffer_write_of_at p data .v _ _
      (NativeMatrix.byte_from_flat_values p.n.toNat p.d.toNat (data.values .v) byte)
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs p data .v _ member)

theorem native_source_launch (p : Params) (profile : MachineProfile) (conditions : LayoutConditions p)
    (data : Inputs p) (valid : data.Valid) (other : InitialMemory) :
    Source.decodeNativeInputSourceLaunch Kernels.FlashAttention.Source.module parameterSymbols {}
      (geometry p) profile (memory (initial:=initial p data other) p) (parameterBase p data other)
      (NativeInput.hostBytes p data.scaleWord) (inputBuffers.map (inputBuffer p data))=
      .ok (kernel p profile (initial p data other)) := by
  have pre:=original_pre_from_native_inputs p conditions data valid other
  apply Source.decodeNativeInputSourceLaunch_of_checks
  · exact native_inputs_initialized p (initial p data other) conditions data valid other
  · exact NativeInput.native_source_launch_decoded p profile _ data.scaleWord data.scale
      valid.scale pre.parameterBytes conditions.geometry

#print axioms native_buffer_writes
#print axioms native_input_writes
#print axioms original_pre_from_native_inputs
#print axioms native_source_launch
end
end FlashAttention.NativeMemory
