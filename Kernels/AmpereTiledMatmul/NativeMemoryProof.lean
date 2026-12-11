import Frontend.NativeLaunch
import Mathlib.Data.List.FinRange
import Kernels.AmpereTiledMatmul.NativeInputProof
import Kernels.AmpereTiledMatmul.NativeMatrixProof
import Kernels.AmpereTiledMatmul.ObservationDomainProof

namespace AmpereTiledMatmul.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The original Pre's non-data fields, with its exact empty-buffer exceptions. -/
structure LayoutConditions (p : Params) : Prop where
  geometry : (geometry p).structuralValidity
  fullWarps : 0<p.warps ∧ p.warps≤32
  rowsDivisible : 16∣p.m.toNat
  colsDivisible : 8∣p.n.toNat
  innerDivisible : 16∣p.k.toNat
  tileCoverage : tileCount p≤p.grid.toNat*p.warps
  aligned : ∀ buffer,0<p.elements buffer →
    (p.pointer buffer).toNat%(if buffer=.c then 4 else 16)=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+buffer.bytes*p.elements buffer≤2^64
  disjoint : ∀ first second,first≠second →
    p.elements first=0 ∨ p.elements second=0 ∨
    (p.pointer first).toNat+first.bytes*p.elements first≤(p.pointer second).toNat ∨
    (p.pointer second).toNat+second.bytes*p.elements second≤(p.pointer first).toNat

theorem LayoutConditions.of_pre {p : Params} {initial : InitialMemory}
    {a : Matrix p.m.toNat p.k.toNat} {b : Matrix p.k.toNat p.n.toNat}
    (pre : Pre p initial a b) : LayoutConditions p :=
  ⟨pre.geometry,pre.fullWarps,pre.rowsDivisible,pre.colsDivisible,pre.innerDivisible,
    pre.tileCoverage,pre.aligned,pre.noWrap,pre.disjoint⟩

theorem LayoutConditions.pre_for (p : Params) (conditions : LayoutConditions p)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (other : InitialMemory) : Pre p (initialFor p a b other) a b :=
  initialFor_pre p a b other conditions.geometry conditions.fullWarps
    conditions.rowsDivisible conditions.colsDivisible conditions.innerDivisible conditions.tileCoverage
    conditions.aligned conditions.noWrap conditions.disjoint

/-- Only A and B are supplied as half input buffers; C is never initialized
with an assumed output, and arbitrary untouched memory is retained. -/
inductive InputBuffer where
  | a | b
  deriving DecidableEq

def InputBuffer.buffer : InputBuffer → Buffer
  | .a=>.a | .b=>.b

def inputAllocation : InputBuffer → Nat
  | .a=>0 | .b=>1

def inputBuffer (p : Params) (buffer : InputBuffer)
    (words : Fin (p.elements buffer.buffer) → BitVec 16) : Source.NativeGlobalBuffer :=
  Source.nativeFloatArrayBuffer (p.pointer buffer.buffer) .f16 (p.elements buffer.buffer) words

def inputValues (p : Params) (buffer : InputBuffer)
    (values : Fin (p.elements buffer.buffer) → ℚ) : List SymbolicByte :=
  Source.nativeFloatArrayValues .f16 (p.elements buffer.buffer) values

def bufferWrites (p : Params) (buffer : InputBuffer) (values : Fin (p.elements buffer.buffer) → ℚ) :
    List (PhysicalByte × SymbolicByte) :=
  List.ofFn fun i : Fin (inputValues p buffer values).length=>
    (⟨inputAllocation buffer,i.val⟩,(inputValues p buffer values)[i.val])

def inputWrites (p : Params) (a : Fin (p.elements .a) → ℚ) (b : Fin (p.elements .b) → ℚ) :
    List (PhysicalByte × SymbolicByte) :=
  bufferWrites p .a a++bufferWrites p .b b

def parameterBase (p : Params) (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=3 then
    if bound : byte.offset<(NativeInput.hostBytes p).length then
      .bits (NativeInput.hostBytes p)[byte.offset]
    else other byte
  else other byte

def initial (p : Params) (a : Fin (p.elements .a) → ℚ) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory) : InitialMemory :=
  fun byte=>(((inputWrites p a b).find? (fun item=>item.1==byte)).map Prod.snd).getD
    (parameterBase p other byte)

theorem input_values_length (p : Params) (buffer : InputBuffer) (values : Fin (p.elements buffer.buffer) → ℚ) :
    (inputValues p buffer values).length=2*p.elements buffer.buffer :=
  Source.nativeFloatArrayValues_length .f16 (p.elements buffer.buffer) values

theorem native_buffer_writes (p : Params) (conditions : LayoutConditions p)
    (buffer : InputBuffer) (words : Fin (p.elements buffer.buffer) → BitVec 16)
    (values : Fin (p.elements buffer.buffer) → ℚ)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f16 (words i)=some (values i)) :
    Source.nativeGlobalBufferWrites (memory p) p.launch.device (inputBuffer p buffer words)=
      .ok (bufferWrites p buffer values) := by
  apply Source.nativeGlobalBufferWrites_of_normalized (memory p) p.launch.device
    (inputBuffer p buffer words) (inputValues p buffer values) (fun i=>⟨inputAllocation buffer,i.val⟩)
    (Source.nativeFloatArrayBuffer_normalized (p.pointer buffer.buffer) .f16 (p.elements buffer.buffer) words values decoded)
  · change (p.pointer buffer.buffer).toNat+
      (Source.nativeFloatArrayBytes .f16 (p.elements buffer.buffer) words).length≤2^64
    rw [Source.nativeFloatArrayBytes_length .f16 (p.elements buffer.buffer) words]
    cases buffer <;> simpa only [InputBuffer.buffer,Buffer.bytes,FloatFormat.bytes] using conditions.noWrap _
  · intro i
    have inside : i.val<2*p.elements buffer.buffer := by simpa only [input_values_length] using i.isLt
    -- Reuse the existing allocation lemma through a mathematical auxiliary
    -- launch. Only its non-data layout fields are used; actual native input
    -- values and the actual initial map are not assumed from this launch.
    let zeroA : Matrix p.m.toNat p.k.toNat:=fun _ _=>0
    let zeroB : Matrix p.k.toNat p.n.toNat:=fun _ _=>0
    have pre:=LayoutConditions.pre_for p conditions zeroA zeroB (fun _=>.bits 0)
    have mapped:=pre_buffer_layout p (initialFor p zeroA zeroB (fun _=>.bits 0))
      zeroA zeroB pre buffer.buffer i.val (by cases buffer <;> simpa only [InputBuffer.buffer,Buffer.bytes] using inside)
    cases buffer <;> simpa only [inputBuffer,Source.nativeFloatArrayBuffer,BitVec.ofNat_add,
      BitVec.ofNat_toNat,BitVec.setWidth_eq,InputBuffer.buffer,inputAllocation,bufferAllocation] using mapped

theorem buffer_keys_unique (p : Params) (buffer : InputBuffer) (values : Fin (p.elements buffer.buffer) → ℚ) :
    ((bufferWrites p buffer values).map Prod.fst).Nodup := by
  simp only [bufferWrites,List.map_ofFn]
  rw [List.ofFn_eq_map]
  exact (List.nodup_finRange _).map (fun i j same=>Fin.ext (congrArg PhysicalByte.offset same))

theorem input_keys_unique (p : Params) (a : Fin (p.elements .a) → ℚ) (b : Fin (p.elements .b) → ℚ) :
    ((inputWrites p a b).map Prod.fst).Nodup := by
  simp only [inputWrites,List.map_append]
  apply List.nodup_append.mpr
  refine ⟨buffer_keys_unique p .a a,buffer_keys_unique p .b b,?_⟩
  intro byte left other right same
  simp only [bufferWrites,List.map_ofFn,List.mem_ofFn] at left right
  obtain ⟨i,first⟩:=left
  obtain ⟨j,last⟩:=right
  have firstAllocation : (0 : Nat)=byte.allocation:=congrArg PhysicalByte.allocation first
  have lastAllocation : (1 : Nat)=other.allocation:=congrArg PhysicalByte.allocation last
  have sameAllocation:=congrArg PhysicalByte.allocation same
  have impossible : (0 : Nat)=1:=firstAllocation.trans (sameAllocation.trans lastAllocation.symm)
  cases impossible

theorem native_input_writes (p : Params) (conditions : LayoutConditions p)
    (wordsA : Fin (p.elements .a) → BitVec 16) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 16) (b : Fin (p.elements .b) → ℚ)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsB i)=some (b i)) :
    Source.nativeGlobalInputWrites (memory p) p.launch.device
      [inputBuffer p .a wordsA,inputBuffer p .b wordsB]=.ok (inputWrites p a b) := by
  have left:=native_buffer_writes p conditions .a wordsA a decodedA
  have right:=native_buffer_writes p conditions .b wordsB b decodedB
  have groups : [inputBuffer p .a wordsA,inputBuffer p .b wordsB].mapM
      (Source.nativeGlobalBufferWrites (memory p) p.launch.device)=
      .ok [bufferWrites p .a a,bufferWrites p .b b] := by
    simp only [List.mapM_cons,List.mapM_nil,left,right,bind,Except.bind,pure,Except.pure]
  have distinct : ([bufferWrites p .a a,bufferWrites p .b b].flatten.map Prod.fst).Nodup := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,inputWrites] using input_keys_unique p a b
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,inputWrites] using
    Source.nativeGlobalInputWrites_of_groups (memory p) p.launch.device
      [inputBuffer p .a wordsA,inputBuffer p .b wordsB]
      [bufferWrites p .a a,bufferWrites p .b b] groups distinct

theorem native_inputs_initialized (p : Params) (conditions : LayoutConditions p)
    (wordsA : Fin (p.elements .a) → BitVec 16) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 16) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsB i)=some (b i)) :
    Source.initializeNativeGlobalInputs (memory p) p.launch.device (parameterBase p other)
      [inputBuffer p .a wordsA,inputBuffer p .b wordsB]=.ok (initial p a b other) :=
  Source.initializeNativeGlobalInputs_of_writes _ _ _ _ _
    (native_input_writes p conditions wordsA a wordsB b decodedA decodedB)

theorem original_pre_from_native_inputs (p : Params) (conditions : LayoutConditions p)
    (wordsA : Fin (p.elements .a) → BitVec 16) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 16) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsB i)=some (b i)) :
    Pre p (initial p a b other)
      (NativeMatrix.realMatrix false p.m.toNat p.k.toNat a)
      (NativeMatrix.realMatrix true p.k.toNat p.n.toNat b) := by
  have checked:=native_input_writes p conditions wordsA a wordsB b decodedA decodedB
  have initialized:=native_inputs_initialized p conditions wordsA a wordsB b other decodedA decodedB
  refine ⟨conditions.geometry,conditions.fullWarps,conditions.rowsDivisible,conditions.colsDivisible,
    conditions.innerDivisible,conditions.tileCoverage,conditions.aligned,conditions.noWrap,conditions.disjoint,?_,?_,?_⟩
  · intro i
    have outside : (⟨3,i.val⟩ : PhysicalByte)∉(inputWrites p a b).map Prod.fst := by
      simp [inputWrites,bufferWrites,List.map_ofFn,List.mem_ofFn,inputAllocation]
    rw [Source.initializeNativeGlobalInputs_frame _ _ _ _ _ _ _ checked initialized outside]
    simp only [parameterBase,ite_true,NativeInput.hostBytes,List.length_ofFn,
      dite_eq_left i.isLt,List.getElem_ofFn]
    exact NativeInput.host_byte_matches p i
  · intro i
    have bound : i.val<(inputValues p .a a).length := by
      change i.val < (Source.nativeFloatArrayValues .f16 (p.elements .a) a).length
      rw [Source.nativeFloatArrayValues_length .f16 (p.elements .a) a]
      exact i.isLt
    have byteAt:=NativeMatrix.byte_from_flat_values .f16 false p.m.toNat p.k.toNat a i
    change (inputValues p .a a)[i.val]?=some
      (matrixByte .f16 false p.m.toNat p.k.toNat (NativeMatrix.realMatrix false p.m.toNat p.k.toNat a) i) at byteAt
    rw [List.getElem?_eq_getElem bound] at byteAt
    have member : (⟨0,i.val⟩,matrixByte .f16 false p.m.toNat p.k.toNat
        (NativeMatrix.realMatrix false p.m.toNat p.k.toNat a) i)∈inputWrites p a b := by
      apply List.mem_append.mpr
      apply Or.inl
      apply List.mem_ofFn.mpr
      exact ⟨⟨i.val,bound⟩,congrArg (fun value=>((⟨0,i.val⟩ : PhysicalByte),value)) (Option.some.inj byteAt)⟩
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized member
  · intro i
    have bound : i.val<(inputValues p .b b).length := by
      change i.val < (Source.nativeFloatArrayValues .f16 (p.elements .b) b).length
      rw [Source.nativeFloatArrayValues_length .f16 (p.elements .b) b]
      exact i.isLt
    have byteAt:=NativeMatrix.byte_from_flat_values .f16 true p.k.toNat p.n.toNat b i
    change (inputValues p .b b)[i.val]?=some
      (matrixByte .f16 true p.k.toNat p.n.toNat (NativeMatrix.realMatrix true p.k.toNat p.n.toNat b) i) at byteAt
    rw [List.getElem?_eq_getElem bound] at byteAt
    have member : (⟨1,i.val⟩,matrixByte .f16 true p.k.toNat p.n.toNat
        (NativeMatrix.realMatrix true p.k.toNat p.n.toNat b) i)∈inputWrites p a b := by
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_ofFn.mpr
      exact ⟨⟨i.val,bound⟩,congrArg (fun value=>((⟨1,i.val⟩ : PhysicalByte),value)) (Option.some.inj byteAt)⟩
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized member

theorem native_source_launch (p : Params) (conditions : LayoutConditions p) (profile : MachineProfile)
    (wordsA : Fin (p.elements .a) → BitVec 16) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 16) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsB i)=some (b i)) :
    Source.decodeNativeInputSourceLaunch Kernels.AmpereTiledMatmul.Source.module parameterSymbols ⟨some .f16⟩
      (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
      [inputBuffer p .a wordsA,inputBuffer p .b wordsB]=.ok (kernel p profile (initial p a b other)) := by
  apply Source.decodeNativeInputSourceLaunch_of_checks
  · exact native_inputs_initialized p conditions wordsA a wordsB b other decodedA decodedB
  · exact NativeInput.native_source_launch_decoded p profile _ conditions.geometry

#print axioms native_buffer_writes
#print axioms native_input_writes
#print axioms original_pre_from_native_inputs
#print axioms native_source_launch
end
end AmpereTiledMatmul.NativeMemory
