import Frontend.NativeLaunch
import Kernels.MoEExperts.NativeInputProof
import Kernels.MoEExperts.NativeBuffersProof
namespace MoEExperts.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def cellIndex {rows cols : Nat} (r : Fin rows) (c : Fin cols) : Fin (rows*cols) :=
  ⟨r.val*cols+c.val,by
    calc r.val*cols+c.val < r.val*cols+cols := Nat.add_lt_add_left c.isLt _
      _ = (r.val+1)*cols := (Nat.succ_mul _ _).symm
      _ ≤ rows*cols := Nat.mul_le_mul_right cols r.isLt⟩

def realTokens (p : Params) (data : Inputs p) : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ:=
  fun i k=>(data.tokens (cellIndex i k) : ℝ)
def realWeights (p : Params) (data : Inputs p) : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ:=
  fun e k j=>(data.weights e (cellIndex k j) : ℝ)

def parameterBase (p : Params) (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=3 then
    if inside : byte.offset<60 then parameterByte p ⟨byte.offset,inside⟩ else other byte
  else other byte

def initial (p : Params) (data : Inputs p) (other : InitialMemory) : InitialMemory := fun byte=>
  (((inputWrites p data).find? (fun item=>item.1==byte)).map Prod.snd).getD (parameterBase p other byte)

theorem native_inputs_initialized (p : Params) (data : Inputs p) (valid : data.Valid)
    (arenaValid : p.arena.Valid) (device : p.launch.device=p.arena.device) (other : InitialMemory) :
    Source.initializeNativeGlobalInputs (memory p) p.launch.device (parameterBase p other)
      (inputBuffers.map (inputBuffer p data))=.ok (initial p data other) :=
  Source.initializeNativeGlobalInputs_of_writes _ _ _ _ _ (native_input_writes p data valid arenaValid device)

theorem buffer_write_of_at (p : Params) (data : Inputs p) (buffer : InputBuffer)
    (offset : Nat) (value : SymbolicByte) (atByte : (inputValues p data buffer)[offset]?=some value) :
    (⟨allocation buffer,offset⟩,value)∈bufferWrites p data buffer := by
  obtain ⟨bound,selected⟩:=List.getElem?_eq_some_iff.mp atByte
  exact List.mem_ofFn.mpr ⟨⟨offset,bound⟩,
    congrArg (fun v=>((⟨allocation buffer,offset⟩ : PhysicalByte),v)) selected⟩

theorem route_write_member (p : Params) (data : Inputs p) (valid : data.Valid)
    (i : Fin p.arena.n.toNat) (byte : Fin 4) :
    (⟨2,4*i.val+byte.val⟩,integerBytes 4 (BitVec.ofNat 32 (data.routes i).val) byte)∈
      bufferWrites p data .route := by
  apply buffer_write_of_at
  have bound : 4*i.val+byte.val<(inputValues p data .route).length := by
    rw [input_values_length];change 4*i.val+byte.val<4*p.arena.n.toNat;have :=i.isLt;have :=byte.isLt;omega
  rw [List.getElem?_eq_getElem bound]
  have divide : (4*i.val+byte.val)/4=i.val := by have :=byte.isLt;omega
  have modulo : (4*i.val+byte.val)%4=byte.val := by have :=byte.isLt;omega
  simp only [inputValues,List.getElem_map,routeBytes,List.getElem_ofFn,divide,modulo]
  rw [valid.routes i]
  rfl

theorem token_write_member (p : Params) (data : Inputs p)
    (i : Fin p.arena.n.toNat) (k : Fin p.arena.d.toNat) (byte : Fin 4) :
    (⟨4,4*(i.val*p.arena.d.toNat+k.val)+byte.val⟩,realBytes .f32 (realTokens p data i k) byte)∈
      bufferWrites p data .tokens := by
  apply buffer_write_of_at
  exact Source.nativeFloatArrayValues_at .f32 _ data.tokens (cellIndex i k) byte

theorem weight_write_member (p : Params) (data : Inputs p)
    (e : Fin 2) (k : Fin p.arena.d.toNat) (j : Fin p.arena.h.toNat) (byte : Fin 4) :
    (⟨5+e.val,4*(k.val*p.arena.h.toNat+j.val)+byte.val⟩,realBytes .f32 (realWeights p data e k j) byte)∈
      bufferWrites p data (.weight e) := by
  have alloc : allocation (.weight e)=5+e.val := by fin_cases e <;> rfl
  rw [←alloc]
  apply buffer_write_of_at
  exact Source.nativeFloatArrayValues_at .f32 _ (data.weights e) (cellIndex k j) byte

theorem buffer_write_in_inputs (p : Params) (data : Inputs p) (buffer : InputBuffer)
    (entry : PhysicalByte × SymbolicByte) (member : entry∈bufferWrites p data buffer) :
    entry∈inputWrites p data := by
  apply List.mem_flatMap.mpr
  refine ⟨buffer,?_,member⟩
  cases buffer with
  | route=>simp [inputBuffers]
  | tokens=>simp [inputBuffers]
  | weight e=>fin_cases e <;> simp [inputBuffers]

/-- Actual bytes supply initialization; all remaining hypotheses are the
original allocation,device and geometry fields. No result/Oracle premise. -/
theorem original_pre_from_native_inputs (p : Params) (data : Inputs p) (valid : data.Valid)
    (arenaValid : p.arena.Valid) (device : p.launch.device=p.arena.device) (other : InitialMemory)
    (geometryValid : (geometry p).structuralValidity) (gridZ : p.grid.z=2) (blockZ : p.block.z=1)
    (rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y)
    (columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x)
    (rowNoWrap : p.grid.y*p.block.y≤2^32) (columnNoWrap : p.grid.x*p.block.x≤2^32) :
    Pre p (initial p data other) data.routes (realTokens p data) (realWeights p data) := by
  have checked:=native_input_writes p data valid arenaValid device
  have initialized:=native_inputs_initialized p data valid arenaValid device other
  refine ⟨arenaValid,device,geometryValid,gridZ,blockZ,rowsCovered,columnsCovered,rowNoWrap,columnNoWrap,?_,?_,?_,?_⟩
  · intro byte
    have outside : (⟨3,byte.val⟩ : PhysicalByte)∉(inputWrites p data).map Prod.fst := by
      intro member
      obtain ⟨entry,inside,equal⟩:=List.mem_map.mp member
      obtain ⟨buffer,_,inBuffer⟩:=List.mem_flatMap.mp inside
      obtain ⟨index,chosen⟩:=List.mem_ofFn.mp inBuffer
      have alloc:=(congrArg (fun pair : PhysicalByte × SymbolicByte=>pair.1.allocation) chosen).trans
        (congrArg PhysicalByte.allocation equal)
      exact MoEPipeline.allocation_not_parameter (arenaBuffer buffer) alloc
    rw [Source.initializeNativeGlobalInputs_frame _ _ _ _ _ _ _ checked initialized outside]
    simp [parameterBase,byte.isLt]
  · intro i byte
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs p data .route _ (route_write_member p data valid i byte))
  · intro i k byte
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs p data .tokens _ (token_write_member p data i k byte))
  · intro e k j byte
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (buffer_write_in_inputs p data (.weight e) _ (weight_write_member p data e k j byte))

theorem native_source_launch (p : Params) (profile : MachineProfile) (data : Inputs p) (valid : data.Valid)
    (arenaValid : p.arena.Valid) (device : p.launch.device=p.arena.device) (other : InitialMemory)
    (geometryValid : (geometry p).structuralValidity) :
    Source.decodeNativeInputSourceLaunch Kernels.MoEExperts.Source.module parameterSymbols {}
      (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
      (inputBuffers.map (inputBuffer p data))=.ok (kernel p profile (initial p data other)) := by
  apply Source.decodeNativeInputSourceLaunch_of_checks
  · exact native_inputs_initialized p data valid arenaValid device other
  · exact NativeInput.native_source_launch_decoded p profile _ geometryValid

#print axioms route_write_member
#print axioms token_write_member
#print axioms weight_write_member
#print axioms original_pre_from_native_inputs
#print axioms native_source_launch
end
end MoEExperts.NativeMemory
