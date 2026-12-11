import Frontend.NativeFloatBufferRules
import Frontend.NativeLaunch
import Kernels.MoECombine.NativeInputProof
namespace MoECombine.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev InputBuffer := Fin 2

def arenaBuffer (buffer : InputBuffer) : MoEPipeline.Buffer:=⟨6+buffer.val,by have :=buffer.isLt;omega⟩
def allocation (buffer : InputBuffer) : Nat:=7+buffer.val

def cellIndex {rows cols : Nat} (r : Fin rows) (c : Fin cols) : Fin (rows*cols) :=
  ⟨r.val*cols+c.val,by
    calc r.val*cols+c.val < r.val*cols+cols := Nat.add_lt_add_left c.isLt _
      _ = (r.val+1)*cols := (Nat.succ_mul _ _).symm
      _ ≤ rows*cols := Nat.mul_le_mul_right cols r.isLt⟩

def realInput (p : Params) (values : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) :
    Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ:=fun i j=>(values (cellIndex i j) : ℝ)

def inputBuffer (p : Params) (buffer : InputBuffer)
    (words : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32) : Source.NativeGlobalBuffer :=
  Source.nativeFloatArrayBuffer (p.arena.pointer (arenaBuffer buffer)) .f32
    (p.arena.n.toNat*p.arena.h.toNat) words

def inputValues (p : Params) (values : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) : List SymbolicByte :=
  Source.nativeFloatArrayValues .f32 (p.arena.n.toNat*p.arena.h.toNat) values

def bufferWrites (p : Params) (buffer : InputBuffer)
    (values : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) : List (PhysicalByte × SymbolicByte) :=
  List.ofFn fun i : Fin (inputValues p values).length=>
    (⟨allocation buffer,i.val⟩,(inputValues p values)[i.val])

def inputWrites (p : Params) (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) :
    List (PhysicalByte × SymbolicByte) := bufferWrites p 0 first++bufferWrites p 1 second

def parameterBase (p : Params) (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=3 then
    if inside : byte.offset<32 then parameterByte p ⟨byte.offset,inside⟩ else other byte
  else other byte

def initial (p : Params) (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ)
    (other : InitialMemory) : InitialMemory := fun byte=>
  (((inputWrites p first second).find? (fun item=>item.1==byte)).map Prod.snd).getD
    (parameterBase p other byte)

theorem input_values_length (p : Params) (values : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) :
    (inputValues p values).length=4*(p.arena.n.toNat*p.arena.h.toNat) :=
  Source.nativeFloatArrayValues_length .f32 _ values

theorem native_buffer_writes (p : Params) (valid : p.arena.Valid)
    (device : p.launch.device=p.arena.device) (buffer : InputBuffer)
    (words : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32)
    (values : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ)
    (decoded : ∀ j,NativeFloatInput.decodeFinite .f32 (words j)=some (values j)) :
    Source.nativeGlobalBufferWrites (memory p) p.launch.device (inputBuffer p buffer words)=
      .ok (bufferWrites p buffer values) := by
  apply Source.nativeGlobalBufferWrites_of_normalized (memory p) p.launch.device
    (inputBuffer p buffer words) (inputValues p values) (fun j=>⟨allocation buffer,j.val⟩)
    (Source.nativeFloatArrayBuffer_normalized _ .f32 _ words values decoded)
  · have bound:=valid.noWrap (arenaBuffer buffer)
    change (p.arena.pointer (arenaBuffer buffer)).toNat+
      (Source.nativeFloatArrayBytes .f32 (p.arena.n.toNat*p.arena.h.toNat) words).length≤2^64
    rw [Source.nativeFloatArrayBytes_length .f32 _ words]
    fin_cases buffer <;> simpa [MoEPipeline.Arena.byteLength,arenaBuffer,Nat.mul_assoc,FloatFormat.bytes] using bound
  · intro j
    have inside : j.val<4*(p.arena.n.toNat*p.arena.h.toNat) := by
      simpa only [input_values_length] using j.isLt
    have extent : j.val<p.arena.byteLength (arenaBuffer buffer) := by
      fin_cases buffer <;> simpa [MoEPipeline.Arena.byteLength,arenaBuffer,Nat.mul_assoc] using inside
    have mapped:=p.arena.layout_buffer_byte valid (arenaBuffer buffer) j.val extent
    fin_cases buffer <;> simpa [memory,device,arenaBuffer,inputBuffer,Source.nativeFloatArrayBuffer,
      allocation,MoEPipeline.allocation,BitVec.ofNat_add] using mapped

theorem buffer_keys_unique (p : Params) (buffer : InputBuffer)
    (values : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) :
    ((bufferWrites p buffer values).map Prod.fst).Nodup := by
  simp only [bufferWrites,List.map_ofFn]
  rw [List.ofFn_eq_map]
  exact (List.nodup_finRange _).map (fun i j same=>Fin.ext (congrArg PhysicalByte.offset same))

theorem input_keys_unique (p : Params) (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) :
    ((inputWrites p first second).map Prod.fst).Nodup := by
  simp only [inputWrites,List.map_append]
  apply List.nodup_append.mpr
  refine ⟨buffer_keys_unique p 0 first,buffer_keys_unique p 1 second,?_⟩
  intro byte left other right same
  simp only [bufferWrites,List.map_ofFn,List.mem_ofFn] at left right
  obtain ⟨i,a⟩:=left
  obtain ⟨j,b⟩:=right
  have firstAllocation : (7 : Nat)=byte.allocation:=congrArg PhysicalByte.allocation a
  have lastAllocation : (8 : Nat)=other.allocation:=congrArg PhysicalByte.allocation b
  have sameAllocation:=congrArg PhysicalByte.allocation same
  have impossible : (7 : Nat)=8:=firstAllocation.trans (sameAllocation.trans lastAllocation.symm)
  cases impossible

theorem native_input_writes (p : Params) (valid : p.arena.Valid)
    (device : p.launch.device=p.arena.device)
    (firstWords secondWords : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32)
    (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ)
    (firstDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (firstWords j)=some (first j))
    (secondDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (secondWords j)=some (second j)) :
    Source.nativeGlobalInputWrites (memory p) p.launch.device
      [inputBuffer p 0 firstWords,inputBuffer p 1 secondWords]=.ok (inputWrites p first second) := by
  have a:=native_buffer_writes p valid device 0 firstWords first firstDecoded
  have b:=native_buffer_writes p valid device 1 secondWords second secondDecoded
  have groups : [inputBuffer p 0 firstWords,inputBuffer p 1 secondWords].mapM
      (Source.nativeGlobalBufferWrites (memory p) p.launch.device)=
      .ok [bufferWrites p 0 first,bufferWrites p 1 second] := by
    simp only [List.mapM_cons,List.mapM_nil,a,b,bind,Except.bind,pure,Except.pure]
  have distinct : ([bufferWrites p 0 first,bufferWrites p 1 second].flatten.map Prod.fst).Nodup := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,inputWrites] using input_keys_unique p first second
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,inputWrites] using
    Source.nativeGlobalInputWrites_of_groups (memory p) p.launch.device _ _ groups distinct

theorem native_inputs_initialized (p : Params) (valid : p.arena.Valid)
    (device : p.launch.device=p.arena.device)
    (firstWords secondWords : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32)
    (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) (other : InitialMemory)
    (firstDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (firstWords j)=some (first j))
    (secondDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (secondWords j)=some (second j)) :
    Source.initializeNativeGlobalInputs (memory p) p.launch.device (parameterBase p other)
      [inputBuffer p 0 firstWords,inputBuffer p 1 secondWords]=.ok (initial p first second other) :=
  Source.initializeNativeGlobalInputs_of_writes _ _ _ _ _
    (native_input_writes p valid device firstWords secondWords first second firstDecoded secondDecoded)

theorem buffer_write_member (p : Params) (buffer : InputBuffer)
    (values : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) (byte : Fin 4) :
    (⟨allocation buffer,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩,
      realBytes .f32 (realInput p values i j) byte)∈bufferWrites p buffer values := by
  let cell:=cellIndex i j
  have bound : 4*cell.val+byte.val<(inputValues p values).length := by
    rw [input_values_length]
    have :=cell.isLt;have :=byte.isLt;omega
  have byteAt:=Source.nativeFloatArrayValues_at .f32 _ values cell byte
  change (inputValues p values)[4*cell.val+byte.val]?=
    some (realBytes .f32 (values cell : ℝ) byte) at byteAt
  rw [List.getElem?_eq_getElem bound] at byteAt
  exact List.mem_ofFn.mpr ⟨⟨4*cell.val+byte.val,bound⟩,
    congrArg (fun value=>((⟨allocation buffer,4*cell.val+byte.val⟩ : PhysicalByte),value))
      (Option.some.inj byteAt)⟩

/-- All assumptions below are exactly original Pre metadata; actual input
bytes and parameters supply its initialization fields, not an Oracle premise. -/
theorem original_pre_from_native_inputs (p : Params) (valid : p.arena.Valid)
    (device : p.launch.device=p.arena.device)
    (firstWords secondWords : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32)
    (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) (other : InitialMemory)
    (firstDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (firstWords j)=some (first j))
    (secondDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (secondWords j)=some (second j))
    (geometryValid : (geometry p).structuralValidity) (gridZ : p.grid.z=1) (blockZ : p.block.z=1)
    (rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y)
    (columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x)
    (rowNoWrap : p.grid.y*p.block.y≤2^32) (columnNoWrap : p.grid.x*p.block.x≤2^32) :
    Pre p (initial p first second other) (realInput p first) (realInput p second) := by
  have checked:=native_input_writes p valid device firstWords secondWords first second firstDecoded secondDecoded
  have initialized:=native_inputs_initialized p valid device firstWords secondWords first second other firstDecoded secondDecoded
  refine ⟨valid,device,geometryValid,gridZ,blockZ,rowsCovered,columnsCovered,rowNoWrap,columnNoWrap,?_,?_,?_⟩
  · intro byte
    have outside : (⟨3,byte.val⟩ : PhysicalByte)∉(inputWrites p first second).map Prod.fst := by
      simp [inputWrites,bufferWrites,List.map_ofFn,List.mem_ofFn,allocation]
    rw [Source.initializeNativeGlobalInputs_frame _ _ _ _ _ _ _ checked initialized outside]
    simp [parameterBase,byte.isLt]
  · intro i j byte
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (List.mem_append.mpr (Or.inl (buffer_write_member p 0 first i j byte)))
  · intro i j byte
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (List.mem_append.mpr (Or.inr (buffer_write_member p 1 second i j byte)))

theorem native_source_launch (p : Params) (profile : MachineProfile) (valid : p.arena.Valid)
    (device : p.launch.device=p.arena.device)
    (firstWords secondWords : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32)
    (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) (other : InitialMemory)
    (firstDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (firstWords j)=some (first j))
    (secondDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (secondWords j)=some (second j))
    (geometryValid : (geometry p).structuralValidity) :
    Source.decodeNativeInputSourceLaunch Kernels.MoECombine.Source.module parameterSymbols {}
      (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
      [inputBuffer p 0 firstWords,inputBuffer p 1 secondWords]=
      .ok (kernel p profile (initial p first second other)) := by
  apply Source.decodeNativeInputSourceLaunch_of_checks
  · exact native_inputs_initialized p valid device firstWords secondWords first second other firstDecoded secondDecoded
  · exact NativeInput.native_source_launch_decoded p profile _ geometryValid

#print axioms native_buffer_writes
#print axioms input_keys_unique
#print axioms native_input_writes
#print axioms native_inputs_initialized
#print axioms buffer_write_member
#print axioms original_pre_from_native_inputs
#print axioms native_source_launch
end
end MoECombine.NativeMemory
