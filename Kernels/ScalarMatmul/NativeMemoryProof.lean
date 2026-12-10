import Frontend.NativeLaunch
import Mathlib.Data.List.FinRange
import Kernels.ScalarMatmul.NativeInputProof
import Kernels.ScalarMatmul.NativeMatrixProof
import Kernels.ScalarMatmul.NonvacuityProof

namespace ScalarMatmul.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Exactly the original Pre's non-data fields. In particular, empty
buffers retain the original alignment and disjointness exceptions. -/
structure LayoutConditions (p : Params) : Prop where
  geometry : (geometry p).structuralValidity
  rowCoverage : p.m.toNat≤p.gridRows*p.blockRows
  colCoverage : p.n.toNat≤p.gridCols*p.blockCols
  rowNoWrap : p.gridRows*p.blockRows≤2^32
  colNoWrap : p.gridCols*p.blockCols≤2^32
  aligned : ∀ buffer,0<p.elements buffer → (p.pointer buffer).toNat%4=0
  noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.elements buffer≤2^64
  disjoint : ∀ first second,first≠second →
    p.elements first=0 ∨ p.elements second=0 ∨
    (p.pointer first).toNat+4*p.elements first≤(p.pointer second).toNat ∨
    (p.pointer second).toNat+4*p.elements second≤(p.pointer first).toNat

theorem LayoutConditions.of_pre {p : Params} {initial : InitialMemory}
    {a : Matrix p.m.toNat p.k.toNat} {b : Matrix p.k.toNat p.n.toNat}
    (pre : Pre p initial a b) : LayoutConditions p :=
  ⟨pre.geometry,pre.rowCoverage,pre.colCoverage,pre.rowNoWrap,pre.colNoWrap,
    pre.aligned,pre.noWrap,pre.disjoint⟩

theorem LayoutConditions.pre_for (p : Params) (conditions : LayoutConditions p)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (other : InitialMemory) : Pre p (initialFor p a b other) a b :=
  initialFor_pre p a b other conditions.geometry conditions.rowCoverage conditions.colCoverage
    conditions.rowNoWrap conditions.colNoWrap conditions.aligned conditions.noWrap conditions.disjoint

def inputBuffer (p : Params) (buffer : Buffer)
    (words : Fin (p.elements buffer) → BitVec 32) : Source.NativeGlobalBuffer :=
  Source.nativeFloatArrayBuffer (p.pointer buffer) .f32 (p.elements buffer) words

def inputValues (p : Params) (buffer : Buffer)
    (values : Fin (p.elements buffer) → ℚ) : List SymbolicByte :=
  Source.nativeFloatArrayValues .f32 (p.elements buffer) values

def bufferWrites (p : Params) (buffer : Buffer) (values : Fin (p.elements buffer) → ℚ) :
    List (PhysicalByte × SymbolicByte) :=
  List.ofFn fun i : Fin (inputValues p buffer values).length=>
    (⟨allocation buffer,i.val⟩,(inputValues p buffer values)[i.val])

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

theorem input_values_length (p : Params) (buffer : Buffer) (values : Fin (p.elements buffer) → ℚ) :
    (inputValues p buffer values).length=4*p.elements buffer :=
  Source.nativeFloatArrayValues_length .f32 (p.elements buffer) values

theorem native_buffer_writes (p : Params) (conditions : LayoutConditions p)
    (buffer : Buffer) (words : Fin (p.elements buffer) → BitVec 32)
    (values : Fin (p.elements buffer) → ℚ)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f32 (words i)=some (values i)) :
    Source.nativeGlobalBufferWrites (memory p) p.launch.device (inputBuffer p buffer words)=
      .ok (bufferWrites p buffer values) := by
  apply Source.nativeGlobalBufferWrites_of_normalized (memory p) p.launch.device
    (inputBuffer p buffer words) (inputValues p buffer values) (fun i=>⟨allocation buffer,i.val⟩)
    (Source.nativeFloatArrayBuffer_normalized (p.pointer buffer) .f32 (p.elements buffer) words values decoded)
  · change (p.pointer buffer).toNat+
      (Source.nativeFloatArrayBytes .f32 (p.elements buffer) words).length≤2^64
    rw [Source.nativeFloatArrayBytes_length .f32 (p.elements buffer) words]
    exact conditions.noWrap buffer
  · intro i
    have inside : i.val<4*p.elements buffer := by simpa only [input_values_length] using i.isLt
    -- Reuse the existing allocation lemma through a mathematical auxiliary
    -- launch. Only its non-data layout fields are used; actual native input
    -- values and the actual initial map are not assumed from this launch.
    let zeroA : Matrix p.m.toNat p.k.toNat:=fun _ _=>0
    let zeroB : Matrix p.k.toNat p.n.toNat:=fun _ _=>0
    have pre:=LayoutConditions.pre_for p conditions zeroA zeroB (fun _=>.bits 0)
    have mapped:=pre_buffer_layout p (initialFor p zeroA zeroB (fun _=>.bits 0))
      zeroA zeroB pre buffer i.val inside
    simpa only [inputBuffer,Source.nativeFloatArrayBuffer,BitVec.ofNat_add,
      BitVec.ofNat_toNat,BitVec.setWidth_eq] using mapped

theorem buffer_keys_unique (p : Params) (buffer : Buffer) (values : Fin (p.elements buffer) → ℚ) :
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
    (wordsA : Fin (p.elements .a) → BitVec 32) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 32) (b : Fin (p.elements .b) → ℚ)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsB i)=some (b i)) :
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
    (wordsA : Fin (p.elements .a) → BitVec 32) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 32) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsB i)=some (b i)) :
    Source.initializeNativeGlobalInputs (memory p) p.launch.device (parameterBase p other)
      [inputBuffer p .a wordsA,inputBuffer p .b wordsB]=.ok (initial p a b other) :=
  Source.initializeNativeGlobalInputs_of_writes _ _ _ _ _
    (native_input_writes p conditions wordsA a wordsB b decodedA decodedB)

theorem original_pre_from_native_inputs (p : Params) (conditions : LayoutConditions p)
    (wordsA : Fin (p.elements .a) → BitVec 32) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 32) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsB i)=some (b i)) :
    Pre p (initial p a b other)
      (NativeMatrix.realMatrix p.m.toNat p.k.toNat a)
      (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) := by
  have checked:=native_input_writes p conditions wordsA a wordsB b decodedA decodedB
  have initialized:=native_inputs_initialized p conditions wordsA a wordsB b other decodedA decodedB
  refine ⟨conditions.geometry,conditions.rowCoverage,conditions.colCoverage,
    conditions.rowNoWrap,conditions.colNoWrap,conditions.aligned,conditions.noWrap,conditions.disjoint,?_,?_,?_⟩
  · intro i
    have outside : (⟨3,i.val⟩ : PhysicalByte)∉(inputWrites p a b).map Prod.fst := by
      simp [inputWrites,bufferWrites,List.map_ofFn,List.mem_ofFn,allocation]
    rw [Source.initializeNativeGlobalInputs_frame _ _ _ _ _ _ _ checked initialized outside]
    simp only [parameterBase,ite_true,NativeInput.hostBytes,List.length_ofFn,
      dite_eq_left i.isLt,List.getElem_ofFn]
    exact NativeInput.host_byte_matches p i
  · intro i
    have bound : i.val<(inputValues p .a a).length := by rw [input_values_length];exact i.isLt
    have byteAt:=NativeMatrix.byte_from_flat_values p.m.toNat p.k.toNat a i
    change (inputValues p .a a)[i.val]?=some
      (matrixByte p.m.toNat p.k.toNat (NativeMatrix.realMatrix p.m.toNat p.k.toNat a) i) at byteAt
    rw [List.getElem?_eq_getElem bound] at byteAt
    have member : (⟨0,i.val⟩,matrixByte p.m.toNat p.k.toNat
        (NativeMatrix.realMatrix p.m.toNat p.k.toNat a) i)∈inputWrites p a b := by
      apply List.mem_append.mpr
      apply Or.inl
      apply List.mem_ofFn.mpr
      exact ⟨⟨i.val,bound⟩,congrArg (fun value=>((⟨0,i.val⟩ : PhysicalByte),value)) (Option.some.inj byteAt)⟩
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized member
  · intro i
    have bound : i.val<(inputValues p .b b).length := by rw [input_values_length];exact i.isLt
    have byteAt:=NativeMatrix.byte_from_flat_values p.k.toNat p.n.toNat b i
    change (inputValues p .b b)[i.val]?=some
      (matrixByte p.k.toNat p.n.toNat (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) i) at byteAt
    rw [List.getElem?_eq_getElem bound] at byteAt
    have member : (⟨1,i.val⟩,matrixByte p.k.toNat p.n.toNat
        (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) i)∈inputWrites p a b := by
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_ofFn.mpr
      exact ⟨⟨i.val,bound⟩,congrArg (fun value=>((⟨1,i.val⟩ : PhysicalByte),value)) (Option.some.inj byteAt)⟩
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _ checked initialized member

theorem native_source_launch (p : Params) (conditions : LayoutConditions p) (profile : MachineProfile)
    (wordsA : Fin (p.elements .a) → BitVec 32) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 32) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsB i)=some (b i)) :
    Source.decodeNativeInputSourceLaunch Kernels.ScalarMatmul.Source.module parameterSymbols {}
      (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
      [inputBuffer p .a wordsA,inputBuffer p .b wordsB]=.ok (kernel p profile (initial p a b other)) := by
  apply Source.decodeNativeInputSourceLaunch_of_checks
  · exact native_inputs_initialized p conditions wordsA a wordsB b other decodedA decodedB
  · exact NativeInput.native_source_launch_decoded p profile _ conditions.geometry

theorem native_correctness_and_nonvacuity (p : Params) (conditions : LayoutConditions p)
    (profile : MachineProfile)
    (wordsA : Fin (p.elements .a) → BitVec 32) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 32) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsB i)=some (b i)) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.ScalarMatmul.Source.module parameterSymbols {}
        (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
        [inputBuffer p .a wordsA,inputBuffer p .b wordsB]=.ok launched ∧
      Pre p launched.initial (NativeMatrix.realMatrix p.m.toNat p.k.toNat a)
        (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p (NativeMatrix.realMatrix p.m.toNat p.k.toNat a)
          (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=original_pre_from_native_inputs p conditions wordsA a wordsB b other decodedA decodedB
  refine ⟨kernel p profile (initial p a b other),
    native_source_launch p conditions profile wordsA a wordsB b other decodedA decodedB,pre,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile _ _ _ pre e consistent complete
  · exact joint_nonvacuity p profile _ _ _ pre

/-- A source launch and original Pre from explicit native zero input words.
This certificate is independent of the correctness/nonvacuity theorem. -/
def NativeZeroPreInstance (p : Params) (profile : MachineProfile) (other : InitialMemory) : Prop :=
  ∃ launched : KernelLaunch,
    Source.decodeNativeInputSourceLaunch Kernels.ScalarMatmul.Source.module parameterSymbols {}
      (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
      [inputBuffer p .a (fun _=>0),inputBuffer p .b (fun _=>0)]=.ok launched ∧
    Pre p launched.initial (NativeMatrix.realMatrix p.m.toNat p.k.toNat (fun _=>0))
      (NativeMatrix.realMatrix p.k.toNat p.n.toNat (fun _=>0))

theorem native_zero_pre_instance (p : Params) (conditions : LayoutConditions p)
    (profile : MachineProfile) (other : InitialMemory) : NativeZeroPreInstance p profile other := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  refine ⟨kernel p profile (initial p (fun _=>0) (fun _=>0) other),?_,?_⟩
  · exact native_source_launch p conditions profile (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0)
      other (fun _=>zero) (fun _=>zero)
  · exact original_pre_from_native_inputs p conditions (fun _=>0) (fun _=>0)
      (fun _=>0) (fun _=>0) other (fun _=>zero) (fun _=>zero)

theorem native_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    NativeZeroPreInstance demoParams profile other := by
  obtain ⟨previous,pre⟩:=ScalarMatmul.pre_satisfiable (fun _ _=>0) (fun _ _=>0)
  exact native_zero_pre_instance demoParams (LayoutConditions.of_pre pre) profile other

theorem native_zero_inner_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    NativeZeroPreInstance zeroInnerParams profile other := by
  obtain ⟨previous,pre⟩:=ScalarMatmul.zero_inner_pre_satisfiable (fun _ _=>0) (fun _ _=>0)
  exact native_zero_pre_instance zeroInnerParams (LayoutConditions.of_pre pre) profile other

#print axioms original_pre_from_native_inputs
#print axioms native_source_launch
#print axioms native_correctness_and_nonvacuity
#print axioms native_pre_satisfiable
#print axioms native_zero_inner_pre_satisfiable
end
end ScalarMatmul.NativeMemory
