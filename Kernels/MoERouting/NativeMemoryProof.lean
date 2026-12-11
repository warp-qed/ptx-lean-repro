import Frontend.NativeFloatBufferRules
import Frontend.NativeLaunch
import Kernels.MoERouting.NativeInputProof
namespace MoERouting.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def arenaBuffer : Buffer → MoEPipeline.Buffer
  | .score0=>0 | .score1=>1 | .route=>2

def inputBuffer (p : Params) (buffer : Buffer) (words : Fin p.n.toNat → BitVec 32) :
    Source.NativeGlobalBuffer := Source.nativeFloatArrayBuffer (p.pointer buffer) .f32 p.n.toNat words

def inputValues (p : Params) (values : Fin p.n.toNat → ℚ) : List SymbolicByte :=
  Source.nativeFloatArrayValues .f32 p.n.toNat values

def bufferWrites (p : Params) (buffer : Buffer) (values : Fin p.n.toNat → ℚ) :
    List (PhysicalByte × SymbolicByte) :=
  List.ofFn fun i : Fin (inputValues p values).length=>
    (⟨allocation buffer,i.val⟩,(inputValues p values)[i.val])

def inputWrites (p : Params) (left right : Fin p.n.toNat → ℚ) :
    List (PhysicalByte × SymbolicByte) := bufferWrites p .score0 left++bufferWrites p .score1 right

def parameterBase (p : Params) (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=3 then
    if inside : byte.offset<28 then parameterByte p ⟨byte.offset,inside⟩ else other byte
  else other byte

def initial (p : Params) (left right : Fin p.n.toNat → ℚ) (other : InitialMemory) : InitialMemory :=
  fun byte=>(((inputWrites p left right).find? (fun item=>item.1==byte)).map Prod.snd).getD
    (parameterBase p other byte)

theorem input_values_length (p : Params) (values : Fin p.n.toNat → ℚ) :
    (inputValues p values).length=4*p.n.toNat :=
  Source.nativeFloatArrayValues_length .f32 p.n.toNat values

theorem native_buffer_writes (p : Params) (valid : p.arena.Valid) (buffer : Buffer)
    (words : Fin p.n.toNat → BitVec 32) (values : Fin p.n.toNat → ℚ)
    (decoded : ∀ j,NativeFloatInput.decodeFinite .f32 (words j)=some (values j)) :
    Source.nativeGlobalBufferWrites (memory p) p.launch.device (inputBuffer p buffer words)=
      .ok (bufferWrites p buffer values) := by
  apply Source.nativeGlobalBufferWrites_of_normalized (memory p) p.launch.device
    (inputBuffer p buffer words) (inputValues p values) (fun j=>⟨allocation buffer,j.val⟩)
    (Source.nativeFloatArrayBuffer_normalized _ .f32 p.n.toNat words values decoded)
  · have bound:=valid.noWrap (arenaBuffer buffer)
    change (p.pointer buffer).toNat+(Source.nativeFloatArrayBytes .f32 p.n.toNat words).length≤2^64
    rw [Source.nativeFloatArrayBytes_length .f32 p.n.toNat words]
    cases buffer <;> simpa [Params.arena,MoEPipeline.Arena.byteLength,arenaBuffer,inputBuffer,
      Source.nativeFloatArrayBuffer,Params.pointer,FloatFormat.bytes] using bound
  · intro j
    have inside : j.val<4*p.n.toNat := by simpa only [input_values_length] using j.isLt
    have extent : j.val<p.arena.byteLength (arenaBuffer buffer) := by
      cases buffer <;> simpa [Params.arena,MoEPipeline.Arena.byteLength,arenaBuffer] using inside
    have mapped:=p.arena.layout_buffer_byte valid (arenaBuffer buffer) j.val extent
    cases buffer <;> simpa [memory,Params.arena,arenaBuffer,inputBuffer,Source.nativeFloatArrayBuffer,
      Params.pointer,allocation,MoEPipeline.allocation,BitVec.ofNat_add] using mapped

theorem buffer_keys_unique (p : Params) (buffer : Buffer) (values : Fin p.n.toNat → ℚ) :
    ((bufferWrites p buffer values).map Prod.fst).Nodup := by
  simp only [bufferWrites,List.map_ofFn]
  rw [List.ofFn_eq_map]
  exact (List.nodup_finRange _).map (fun i j same=>Fin.ext (congrArg PhysicalByte.offset same))

theorem input_keys_unique (p : Params) (left right : Fin p.n.toNat → ℚ) :
    ((inputWrites p left right).map Prod.fst).Nodup := by
  simp only [inputWrites,List.map_append]
  apply List.nodup_append.mpr
  refine ⟨buffer_keys_unique p .score0 left,buffer_keys_unique p .score1 right,?_⟩
  intro byte left other right same
  simp only [bufferWrites,List.map_ofFn,List.mem_ofFn] at left right
  obtain ⟨i,first⟩:=left
  obtain ⟨j,last⟩:=right
  have firstAllocation : (0 : Nat)=byte.allocation:=congrArg PhysicalByte.allocation first
  have lastAllocation : (1 : Nat)=other.allocation:=congrArg PhysicalByte.allocation last
  have sameAllocation:=congrArg PhysicalByte.allocation same
  have impossible : (0 : Nat)=1:=firstAllocation.trans (sameAllocation.trans lastAllocation.symm)
  cases impossible

theorem native_input_writes (p : Params) (valid : p.arena.Valid)
    (leftWords rightWords : Fin p.n.toNat → BitVec 32) (left right : Fin p.n.toNat → ℚ)
    (leftDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (leftWords j)=some (left j))
    (rightDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (rightWords j)=some (right j)) :
    Source.nativeGlobalInputWrites (memory p) p.launch.device
      [inputBuffer p .score0 leftWords,inputBuffer p .score1 rightWords]=.ok (inputWrites p left right) := by
  have a:=native_buffer_writes p valid .score0 leftWords left leftDecoded
  have b:=native_buffer_writes p valid .score1 rightWords right rightDecoded
  have groups : [inputBuffer p .score0 leftWords,inputBuffer p .score1 rightWords].mapM
      (Source.nativeGlobalBufferWrites (memory p) p.launch.device)=
      .ok [bufferWrites p .score0 left,bufferWrites p .score1 right] := by
    simp only [List.mapM_cons,List.mapM_nil,a,b,bind,Except.bind,pure,Except.pure]
  have distinct : ([bufferWrites p .score0 left,bufferWrites p .score1 right].flatten.map Prod.fst).Nodup := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,inputWrites] using input_keys_unique p left right
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,inputWrites] using
    Source.nativeGlobalInputWrites_of_groups (memory p) p.launch.device _ _ groups distinct

theorem native_inputs_initialized (p : Params) (valid : p.arena.Valid)
    (leftWords rightWords : Fin p.n.toNat → BitVec 32) (left right : Fin p.n.toNat → ℚ)
    (other : InitialMemory)
    (leftDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (leftWords j)=some (left j))
    (rightDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (rightWords j)=some (right j)) :
    Source.initializeNativeGlobalInputs (memory p) p.launch.device (parameterBase p other)
      [inputBuffer p .score0 leftWords,inputBuffer p .score1 rightWords]=
      .ok (initial p left right other) :=
  Source.initializeNativeGlobalInputs_of_writes _ _ _ _ _
    (native_input_writes p valid leftWords rightWords left right leftDecoded rightDecoded)

#print axioms native_buffer_writes
#print axioms input_keys_unique
#print axioms native_input_writes
#print axioms native_inputs_initialized

theorem buffer_write_member (p : Params) (buffer : Buffer) (values : Fin p.n.toNat → ℚ)
    (j : Fin p.n.toNat) (byte : Fin 4) :
    (⟨allocation buffer,4*j.val+byte.val⟩,realBytes .f32 (values j : ℝ) byte)∈
      bufferWrites p buffer values := by
  have bound : 4*j.val+byte.val<(inputValues p values).length := by
    rw [input_values_length]
    have :=j.isLt;have :=byte.isLt;omega
  have byteAt:=Source.nativeFloatArrayValues_at .f32 p.n.toNat values j byte
  change (inputValues p values)[4*j.val+byte.val]?=some (realBytes .f32 (values j : ℝ) byte) at byteAt
  rw [List.getElem?_eq_getElem bound] at byteAt
  exact List.mem_ofFn.mpr ⟨⟨4*j.val+byte.val,bound⟩,
    congrArg (fun value=>((⟨allocation buffer,4*j.val+byte.val⟩ : PhysicalByte),value))
      (Option.some.inj byteAt)⟩

/-- Derive the unmodified original Pre from actual finite input words.
Only original geometry/coverage/allocation metadata are external obligations. -/
theorem original_pre_from_native_inputs (p : Params) (valid : p.arena.Valid)
    (leftWords rightWords : Fin p.n.toNat → BitVec 32) (left right : Fin p.n.toNat → ℚ)
    (other : InitialMemory)
    (leftDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (leftWords j)=some (left j))
    (rightDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (rightWords j)=some (right j))
    (geometryValid : (geometry p).structuralValidity)
    (coverage : p.n.toNat≤p.grid*p.block) (indexNoWrap : p.grid*p.block≤2^32) :
    Pre p (initial p left right other) (fun j=>(left j : ℝ)) (fun j=>(right j : ℝ)) := by
  have checked:=native_input_writes p valid leftWords rightWords left right leftDecoded rightDecoded
  have initialized:=native_inputs_initialized p valid leftWords rightWords left right other leftDecoded rightDecoded
  refine ⟨geometryValid,coverage,indexNoWrap,?_,?_,?_,?_,?_,?_,valid⟩
  · intro buffer positive
    have extent : 0<p.arena.byteLength (arenaBuffer buffer) := by
      cases buffer <;> simp [Params.arena,MoEPipeline.Arena.byteLength,arenaBuffer] <;> omega
    have aligned:=valid.aligned (arenaBuffer buffer) extent
    cases buffer <;> simpa [Params.arena,arenaBuffer,Params.pointer] using aligned
  · intro buffer
    have bound:=valid.noWrap (arenaBuffer buffer)
    cases buffer <;> simpa [Params.arena,MoEPipeline.Arena.byteLength,arenaBuffer,Params.pointer] using bound
  · intro first last different
    have separate : arenaBuffer first≠arenaBuffer last := by
      cases first <;> cases last <;> simp_all [arenaBuffer]
    have ordered:=valid.disjoint (arenaBuffer first) (arenaBuffer last) separate
    cases first <;> cases last <;>
      simp_all [Params.arena,MoEPipeline.Arena.byteLength,arenaBuffer,Params.pointer] <;> omega
  · intro j
    have outside : (⟨3,j.val⟩ : PhysicalByte)∉(inputWrites p left right).map Prod.fst := by
      simp [inputWrites,bufferWrites,List.map_ofFn,List.mem_ofFn,allocation]
    rw [Source.initializeNativeGlobalInputs_frame _ _ _ _ _ _ _ checked initialized outside]
    simp [parameterBase,j.isLt]
  · intro j byte
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (List.mem_append.mpr (Or.inl (buffer_write_member p .score0 left j byte)))
  · intro j byte
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized
      (List.mem_append.mpr (Or.inr (buffer_write_member p .score1 right j byte)))

/-- Actual host and device buffers are passed to the existing source launch. -/
theorem native_source_launch (p : Params) (profile : MachineProfile) (valid : p.arena.Valid)
    (leftWords rightWords : Fin p.n.toNat → BitVec 32) (left right : Fin p.n.toNat → ℚ)
    (other : InitialMemory)
    (leftDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (leftWords j)=some (left j))
    (rightDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (rightWords j)=some (right j))
    (geometryValid : (geometry p).structuralValidity) :
    Source.decodeNativeInputSourceLaunch Kernels.MoERouting.Source.module parameterSymbols {}
      (geometry p) profile (memory p) (parameterBase p other)
      (NativeInput.hostBytes p) [inputBuffer p .score0 leftWords,inputBuffer p .score1 rightWords]=
      .ok (kernel p profile (initial p left right other)) := by
  apply Source.decodeNativeInputSourceLaunch_of_checks
  · exact native_inputs_initialized p valid leftWords rightWords left right other leftDecoded rightDecoded
  · exact NativeInput.native_source_launch_decoded p profile _ geometryValid

#print axioms buffer_write_member
#print axioms original_pre_from_native_inputs
#print axioms native_source_launch

end
end MoERouting.NativeMemory
