import Frontend.NativeFloatBufferRules
import Frontend.NativeLaunch
import Mathlib.Data.List.FinRange
import Kernels.Elementwise.NativeInputProof
import Kernels.Elementwise.NonvacuityProof

namespace Elementwise.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def inputBuffer (p : Params) (words : Fin p.n.toNat → BitVec 32) : Source.NativeGlobalBuffer :=
  Source.nativeFloatArrayBuffer p.x .f32 p.n.toNat words

def inputValues (p : Params) (values : Fin p.n.toNat → ℚ) : List SymbolicByte :=
  Source.nativeFloatArrayValues .f32 p.n.toNat values

def inputWrites (p : Params) (values : Fin p.n.toNat → ℚ) : List (PhysicalByte × SymbolicByte) :=
  List.ofFn fun i : Fin (inputValues p values).length=>
    (⟨0,i.val⟩,(inputValues p values)[i.val])

def parameterBase (p : Params) (alpha beta : ℚ) (other : InitialMemory) : InitialMemory :=
  fun byte=>if byte.allocation=2 then
    if bound : byte.offset<28 then parameterByte p (alpha : ℝ) (beta : ℝ) ⟨byte.offset,bound⟩
    else other byte
  else other byte

def initial (p : Params) (values : Fin p.n.toNat → ℚ) (alpha beta : ℚ)
    (other : InitialMemory) : InitialMemory :=
  fun byte=>(((inputWrites p values).find? (fun item=>item.1==byte)).map Prod.snd).getD
    (parameterBase p alpha beta other byte)

theorem input_values_length (p : Params) (values : Fin p.n.toNat → ℚ) :
    (inputValues p values).length=4*p.n.toNat :=
  Source.nativeFloatArrayValues_length .f32 p.n.toNat values

theorem native_buffer_writes (p : Params) (entryInitial : InitialMemory)
    (words : Fin p.n.toNat → BitVec 32) (values : Fin p.n.toNat → ℚ)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f32 (words i)=some (values i))
    (noWrap : p.x.toNat+4*p.n.toNat≤2^64) :
    Source.nativeGlobalBufferWrites (memory (initial:=entryInitial) p) p.launch.device
      (inputBuffer p words)=.ok (inputWrites p values) := by
  apply Source.nativeGlobalBufferWrites_of_normalized (memory (initial:=entryInitial) p)
    p.launch.device (inputBuffer p words) (inputValues p values) (fun i=>⟨0,i.val⟩)
    (Source.nativeFloatArrayBuffer_normalized p.x .f32 p.n.toNat words values decoded)
  · change p.x.toNat+(Source.nativeFloatArrayBytes .f32 p.n.toNat words).length≤2^64
    rw [Source.nativeFloatArrayBytes_length .f32 p.n.toNat words]
    exact noWrap
  · intro i
    have inside : i.val<4*p.n.toNat := by simpa only [input_values_length] using i.isLt
    have addressBound : p.x.toNat+i.val<2^64 := by omega
    have offsetBound : i.val<2^64 := by omega
    have lower : p.x.toNat≤p.x.toNat+i.val := by omega
    have upper : p.x.toNat+i.val<p.x.toNat+4*p.n.toNat := by omega
    have modAddress : (p.x.toNat+i.val)%18446744073709551616=p.x.toNat+i.val :=
      Nat.mod_eq_of_lt addressBound
    simp [inputBuffer,Source.nativeFloatArrayBuffer,memory,BitVec.add_def,BitVec.toNat_ofNat,
      modAddress,Nat.mod_eq_of_lt offsetBound,lower,upper]

theorem input_keys_unique (p : Params) (values : Fin p.n.toNat → ℚ) :
    ((inputWrites p values).map Prod.fst).Nodup := by
  simp only [inputWrites,List.map_ofFn]
  rw [List.ofFn_eq_map]
  exact (List.nodup_finRange _).map (fun i j same=>Fin.ext (congrArg PhysicalByte.offset same))

theorem native_input_writes (p : Params) (entryInitial : InitialMemory)
    (words : Fin p.n.toNat → BitVec 32) (values : Fin p.n.toNat → ℚ)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f32 (words i)=some (values i))
    (noWrap : p.x.toNat+4*p.n.toNat≤2^64) :
    Source.nativeGlobalInputWrites (memory (initial:=entryInitial) p) p.launch.device
      [inputBuffer p words]=.ok (inputWrites p values) := by
  have checked:=native_buffer_writes p entryInitial words values decoded noWrap
  have groups : [inputBuffer p words].mapM
      (Source.nativeGlobalBufferWrites (memory (initial:=entryInitial) p) p.launch.device)=
      .ok [inputWrites p values] := by
    simp only [List.mapM_cons,List.mapM_nil,checked,bind,Except.bind,pure,Except.pure]
  have distinct : ([inputWrites p values].flatten.map Prod.fst).Nodup := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using input_keys_unique p values
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using
    Source.nativeGlobalInputWrites_of_groups (memory (initial:=entryInitial) p)
      p.launch.device [inputBuffer p words] [inputWrites p values] groups distinct

theorem native_inputs_initialized (p : Params) (words : Fin p.n.toNat → BitVec 32)
    (values : Fin p.n.toNat → ℚ) (alpha beta : ℚ) (other : InitialMemory)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f32 (words i)=some (values i))
    (noWrap : p.x.toNat+4*p.n.toNat≤2^64) :
    Source.initializeNativeGlobalInputs (memory (initial:=initial p values alpha beta other) p)
      p.launch.device (parameterBase p alpha beta other) [inputBuffer p words]=
      .ok (initial p values alpha beta other) :=
  Source.initializeNativeGlobalInputs_of_writes _ _ _ _ _
    (native_input_writes p (initial p values alpha beta other) words values decoded noWrap)

/-- The original Pre is derived from actual normalized host/device inputs.
All geometry, alignment, coverage, bounds and nonaliasing obligations retain
their original meaning. No input-data or expected-output Oracle is assumed. -/
theorem original_pre_from_native_inputs (p : Params) (words : Fin p.n.toNat → BitVec 32)
    (values : Fin p.n.toNat → ℚ) (alpha beta : ℚ) (other : InitialMemory)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f32 (words i)=some (values i))
    (valid : (geometry p).structuralValidity)
    (coverage : p.n.toNat≤p.grid*p.block) (indexNoWrap : p.grid*p.block≤2^32)
    (aligned : ∀ buffer,(p.pointer buffer).toNat%4=0)
    (noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat≤2^64)
    (disjoint : p.x.toNat+4*p.n.toNat≤p.y.toNat ∨ p.y.toNat+4*p.n.toNat≤p.x.toNat) :
    Pre p (initial p values alpha beta other) (fun i=>(values i : ℝ)) (alpha : ℝ) (beta : ℝ) := by
  have checked:=native_input_writes p (initial p values alpha beta other) words values decoded (noWrap .x)
  have initialized:=native_inputs_initialized p words values alpha beta other decoded (noWrap .x)
  refine ⟨valid,coverage,indexNoWrap,aligned,noWrap,disjoint,?_,?_⟩
  · intro i
    have outside : (⟨2,i.val⟩ : PhysicalByte)∉(inputWrites p values).map Prod.fst := by
      simp [inputWrites,List.map_ofFn,List.mem_ofFn]
    rw [Source.initializeNativeGlobalInputs_frame _ _ _ _ _ _ _ checked initialized outside]
    simp [parameterBase,i.isLt]
  · intro i j
    have bound : 4*i.val+j.val<(inputValues p values).length := by
      rw [input_values_length]
      have :=i.isLt;have :=j.isLt;omega
    have byteAt:=Source.nativeFloatArrayValues_at .f32 p.n.toNat values i j
    change (inputValues p values)[4*i.val+j.val]?=some (realBytes .f32 (values i : ℝ) j) at byteAt
    rw [List.getElem?_eq_getElem bound] at byteAt
    have member : (⟨0,4*i.val+j.val⟩,realBytes .f32 (values i : ℝ) j)∈inputWrites p values := by
      apply List.mem_ofFn.mpr
      refine ⟨⟨4*i.val+j.val,bound⟩,?_⟩
      exact congrArg (fun value=>((⟨0,4*i.val+j.val⟩ : PhysicalByte),value)) (Option.some.inj byteAt)
    exact Source.initializeNativeGlobalInputs_at_written _ _ _ _ _ _ _ _
      checked initialized member

theorem native_source_launch (p : Params) (profile : MachineProfile)
    (words : Fin p.n.toNat → BitVec 32) (values : Fin p.n.toNat → ℚ)
    (alphaWord betaWord : BitVec 32) (alpha beta : ℚ) (other : InitialMemory)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f32 (words i)=some (values i))
    (alphaDecoded : NativeFloatInput.decodeFinite .f32 alphaWord=some alpha)
    (betaDecoded : NativeFloatInput.decodeFinite .f32 betaWord=some beta)
    (valid : (geometry p).structuralValidity)
    (coverage : p.n.toNat≤p.grid*p.block) (indexNoWrap : p.grid*p.block≤2^32)
    (aligned : ∀ buffer,(p.pointer buffer).toNat%4=0)
    (noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat≤2^64)
    (disjoint : p.x.toNat+4*p.n.toNat≤p.y.toNat ∨ p.y.toNat+4*p.n.toNat≤p.x.toNat) :
    Source.decodeNativeInputSourceLaunch Kernels.Elementwise.Source.module parameterSymbols {}
      (geometry p) profile (memory (initial:=initial p values alpha beta other) p)
      (parameterBase p alpha beta other) (NativeInput.hostBytes p alphaWord betaWord) [inputBuffer p words]=
      .ok (kernel p profile (initial p values alpha beta other)) := by
  have pre:=original_pre_from_native_inputs p words values alpha beta other decoded
    valid coverage indexNoWrap aligned noWrap disjoint
  apply Source.decodeNativeInputSourceLaunch_of_checks
  · exact native_inputs_initialized p words values alpha beta other decoded (noWrap .x)
  · exact NativeInput.native_source_launch_decoded p profile _ _ alphaWord betaWord alpha beta
      pre alphaDecoded betaDecoded

theorem native_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (words : Fin p.n.toNat → BitVec 32) (values : Fin p.n.toNat → ℚ)
    (alphaWord betaWord : BitVec 32) (alpha beta : ℚ) (other : InitialMemory)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f32 (words i)=some (values i))
    (alphaDecoded : NativeFloatInput.decodeFinite .f32 alphaWord=some alpha)
    (betaDecoded : NativeFloatInput.decodeFinite .f32 betaWord=some beta)
    (valid : (geometry p).structuralValidity)
    (coverage : p.n.toNat≤p.grid*p.block) (indexNoWrap : p.grid*p.block≤2^32)
    (aligned : ∀ buffer,(p.pointer buffer).toNat%4=0)
    (noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat≤2^64)
    (disjoint : p.x.toNat+4*p.n.toNat≤p.y.toNat ∨ p.y.toNat+4*p.n.toNat≤p.x.toNat) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.Elementwise.Source.module parameterSymbols {}
        (geometry p) profile (memory (initial:=initial p values alpha beta other) p)
        (parameterBase p alpha beta other) (NativeInput.hostBytes p alphaWord betaWord) [inputBuffer p words]=.ok launched ∧
      Pre p launched.initial (fun i=>(values i : ℝ)) (alpha : ℝ) (beta : ℝ) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p (fun i=>(values i : ℝ)) (alpha : ℝ) (beta : ℝ) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=original_pre_from_native_inputs p words values alpha beta other decoded
    valid coverage indexNoWrap aligned noWrap disjoint
  refine ⟨kernel p profile (initial p values alpha beta other),
    native_source_launch p profile words values alphaWord betaWord alpha beta other decoded
      alphaDecoded betaDecoded valid coverage indexNoWrap aligned noWrap disjoint,pre,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile _ _ _ _ pre e consistent complete
  · exact joint_nonvacuity p profile _ _ _ _ pre

theorem native_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.Elementwise.Source.module parameterSymbols {}
        (geometry demoParams) profile
        (memory (initial:=initial demoParams (fun _=>0) 0 0 other) demoParams)
        (parameterBase demoParams 0 0 other) (NativeInput.hostBytes demoParams 0 0)
        [inputBuffer demoParams (fun _=>0)]=.ok launched ∧
      Pre demoParams launched.initial (fun _=>0) 0 0 ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post demoParams (fun _=>0) 0 0 e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  obtain ⟨old,pre⟩:=Elementwise.pre_satisfiable (fun _=>0) 0 0
  simpa using native_correctness_and_nonvacuity demoParams profile (fun _=>0) (fun _=>0)
    0 0 0 0 other (fun _=>zero) zero zero pre.geometry pre.coverage pre.indexNoWrap
    pre.aligned pre.noWrap pre.disjoint

#print axioms original_pre_from_native_inputs
#print axioms native_source_launch
#print axioms native_correctness_and_nonvacuity
#print axioms native_pre_satisfiable
end
end Elementwise.NativeMemory
