import Frontend.NativeFloatBufferRules
import Kernels.MoEExperts.Kernel
namespace MoEExperts.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

inductive InputBuffer where
  | route | tokens | weight (expert : Fin 2)
  deriving DecidableEq

def inputBuffers : List InputBuffer:=[.route,.tokens,.weight 0,.weight 1]

def arenaBuffer : InputBuffer → MoEPipeline.Buffer
  | .route=>2 | .tokens=>3 | .weight e=>⟨4+e.val,by have :=e.isLt;omega⟩

def allocation (buffer : InputBuffer) : Nat:=MoEPipeline.allocation (arenaBuffer buffer)

theorem allocation_injective : Function.Injective allocation := by
  intro a b equal
  have same:=MoEPipeline.allocation_injective equal
  have index:=congrArg Fin.val same
  cases a <;> cases b <;> simp only [arenaBuffer] at index
  all_goals first | congr 1;exact Fin.ext (by omega) | rfl | omega

def count (p : Params) : InputBuffer → Nat
  | .route=>p.arena.n.toNat
  | .tokens=>p.arena.n.toNat*p.arena.d.toNat
  | .weight _=>p.arena.d.toNat*p.arena.h.toNat

/-- Concrete native input arrays and their mathematical decoded values.
Validity below checks conversion,never a load answer or a computed output. -/
structure Inputs (p : Params) where
  routeWords : Fin p.arena.n.toNat → BitVec 32
  routes : Fin p.arena.n.toNat → Fin 2
  tokenWords : Fin (p.arena.n.toNat*p.arena.d.toNat) → BitVec 32
  tokens : Fin (p.arena.n.toNat*p.arena.d.toNat) → ℚ
  weightWords : Fin 2 → Fin (p.arena.d.toNat*p.arena.h.toNat) → BitVec 32
  weights : Fin 2 → Fin (p.arena.d.toNat*p.arena.h.toNat) → ℚ

structure Inputs.Valid {p : Params} (data : Inputs p) : Prop where
  routes : ∀ i,data.routeWords i=BitVec.ofNat 32 (data.routes i).val
  tokens : ∀ i,NativeFloatInput.decodeFinite .f32 (data.tokenWords i)=some (data.tokens i)
  weights : ∀ e i,NativeFloatInput.decodeFinite .f32 (data.weightWords e i)=some (data.weights e i)

def routeBytes (p : Params) (data : Inputs p) : List (BitVec 8) :=
  List.ofFn fun i : Fin (4*p.arena.n.toNat)=>
    bitBytes 4 (data.routeWords ⟨i.val/4,by have :=i.isLt;omega⟩) ⟨i.val%4,by omega⟩

def inputValues (p : Params) (data : Inputs p) : InputBuffer → List SymbolicByte
  | .route=>(routeBytes p data).map SymbolicByte.bits
  | .tokens=>Source.nativeFloatArrayValues .f32 _ data.tokens
  | .weight e=>Source.nativeFloatArrayValues .f32 _ (data.weights e)

def inputBuffer (p : Params) (data : Inputs p) : InputBuffer → Source.NativeGlobalBuffer
  | .route=>⟨p.arena.pointer 2,routeBytes p data,[]⟩
  | .tokens=>Source.nativeFloatArrayBuffer (p.arena.pointer 3) .f32 _ data.tokenWords
  | .weight e=>Source.nativeFloatArrayBuffer (p.arena.pointer (arenaBuffer (.weight e))) .f32 _ (data.weightWords e)

def bufferWrites (p : Params) (data : Inputs p) (buffer : InputBuffer) : List (PhysicalByte × SymbolicByte) :=
  List.ofFn fun i : Fin (inputValues p data buffer).length=>
    (⟨allocation buffer,i.val⟩,(inputValues p data buffer)[i.val])

def inputWrites (p : Params) (data : Inputs p) : List (PhysicalByte × SymbolicByte) :=
  inputBuffers.flatMap (bufferWrites p data)

theorem input_values_length (p : Params) (data : Inputs p) (buffer : InputBuffer) :
    (inputValues p data buffer).length=4*count p buffer := by
  cases buffer with
  | route=>simp [inputValues,routeBytes,count]
  | tokens=>exact Source.nativeFloatArrayValues_length .f32 _ _
  | weight e=>exact Source.nativeFloatArrayValues_length .f32 _ _

theorem input_bytes_length (p : Params) (data : Inputs p) (buffer : InputBuffer) :
    (inputBuffer p data buffer).bytes.length=4*count p buffer := by
  cases buffer with
  | route=>simp [inputBuffer,routeBytes,count]
  | tokens=>exact Source.nativeFloatArrayBytes_length .f32 _ _
  | weight e=>exact Source.nativeFloatArrayBytes_length .f32 _ _

theorem input_normalized (p : Params) (data : Inputs p) (valid : data.Valid) (buffer : InputBuffer) :
    Source.nativeGlobalBufferBytes (inputBuffer p data buffer)=.ok (inputValues p data buffer) := by
  cases buffer with
  | route=>exact Source.nativeGlobalBufferBytes_raw _ _
  | tokens=>exact Source.nativeFloatArrayBuffer_normalized _ .f32 _ _ _ valid.tokens
  | weight e=>exact Source.nativeFloatArrayBuffer_normalized _ .f32 _ _ _ (valid.weights e)

theorem input_extent (p : Params) (buffer : InputBuffer) :
    p.arena.byteLength (arenaBuffer buffer)=4*count p buffer := by
  cases buffer with
  | route=>rfl
  | tokens=>simp [arenaBuffer,count,MoEPipeline.Arena.byteLength,Nat.mul_assoc]
  | weight e=>fin_cases e <;> simp [arenaBuffer,count,MoEPipeline.Arena.byteLength,Nat.mul_assoc]

theorem input_address (p : Params) (data : Inputs p) (buffer : InputBuffer) :
    (inputBuffer p data buffer).address=p.arena.pointer (arenaBuffer buffer) := by cases buffer <;> rfl

theorem native_buffer_writes (p : Params) (data : Inputs p) (valid : data.Valid)
    (arenaValid : p.arena.Valid) (device : p.launch.device=p.arena.device) (buffer : InputBuffer) :
    Source.nativeGlobalBufferWrites (memory p) p.launch.device (inputBuffer p data buffer)=
      .ok (bufferWrites p data buffer) := by
  apply Source.nativeGlobalBufferWrites_of_normalized (memory p) p.launch.device
    (inputBuffer p data buffer) (inputValues p data buffer) (fun i=>⟨allocation buffer,i.val⟩)
    (input_normalized p data valid buffer)
  · have bound:=arenaValid.noWrap (arenaBuffer buffer)
    rw [input_address,input_bytes_length]
    simpa only [input_extent,memory,AddressWidths.forSpace,AddressWidth.bits] using bound
  · intro i
    have inside : i.val<4*count p buffer := by simpa only [input_values_length] using i.isLt
    have mapped:=p.arena.layout_buffer_byte arenaValid (arenaBuffer buffer) i.val (by rw [input_extent];exact inside)
    simpa [memory,device,input_address,allocation,BitVec.ofNat_add] using mapped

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

theorem native_input_writes (p : Params) (data : Inputs p) (valid : data.Valid)
    (arenaValid : p.arena.Valid) (device : p.launch.device=p.arena.device) :
    Source.nativeGlobalInputWrites (memory p) p.launch.device (inputBuffers.map (inputBuffer p data))=
      .ok (inputWrites p data) := by
  have a:=native_buffer_writes p data valid arenaValid device .route
  have b:=native_buffer_writes p data valid arenaValid device .tokens
  have c:=native_buffer_writes p data valid arenaValid device (.weight 0)
  have d:=native_buffer_writes p data valid arenaValid device (.weight 1)
  have groups : (inputBuffers.map (inputBuffer p data)).mapM
      (Source.nativeGlobalBufferWrites (memory p) p.launch.device)=
      .ok (inputBuffers.map (bufferWrites p data)) := by
    simp only [inputBuffers,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,a,b,c,d,
      bind,Except.bind,pure,Except.pure]
  have flattened : (inputBuffers.map (bufferWrites p data)).flatten=inputWrites p data := by
    simp only [inputBuffers,inputWrites,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have distinct : ((inputBuffers.map (bufferWrites p data)).flatten.map Prod.fst).Nodup := by
    rw [flattened]
    exact groups_keys_unique p data inputBuffers (by decide)
  have actual:=Source.nativeGlobalInputWrites_of_groups (memory p) p.launch.device _ _ groups distinct
  rw [flattened] at actual
  exact actual

#print axioms allocation_injective
#print axioms native_buffer_writes
#print axioms groups_keys_unique
#print axioms native_input_writes
end
end MoEExperts.NativeMemory
