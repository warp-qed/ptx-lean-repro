import Frontend.NativeMemoryRules
import Frontend.NativeLaunch
import Kernels.TwoThreadAdd.NativeInputProof

namespace TwoThreadAdd.Unified.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual little-endian bytes of the two arbitrary input words. -/
def inputBytes (input : Tid → Word) : List (BitVec 8) :=
  List.ofFn fun i : Fin 8=>
    bitBytes 4 (input ⟨i.val/4,by omega⟩) ⟨i.val%4,by omega⟩

def inputValue (input : Tid → Word) (i : Fin 8) : SymbolicByte :=
  integerBytes 4 (input ⟨i.val/4,by omega⟩) ⟨i.val%4,by omega⟩

def inputBuffer (p : Params) (buffer : Buffer) (input : Tid → Word) :
    Source.NativeGlobalBuffer :=
  ⟨BitVec.ofNat 64 (p.base buffer),inputBytes input,[]⟩

def inputBuffers (p : Params) (a b : Tid → Word) : List Source.NativeGlobalBuffer :=
  [inputBuffer p .a a,inputBuffer p .b b]

def bufferWrites (allocation : Nat) (input : Tid → Word) :
    List (PhysicalByte × SymbolicByte) :=
  List.ofFn fun i : Fin 8=>(⟨allocation,i.val⟩,inputValue input i)

def inputWrites (a b : Tid → Word) : List (PhysicalByte × SymbolicByte) :=
  bufferWrites 0 a++bufferWrites 1 b

/-- The parameter allocation is populated from the actual host argument image.
No input words or expected outputs are supplied to this base map. -/
def parameterBase (p : Params) (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=3 then
    if h : byte.offset<(NativeInput.hostBytes p).length then
      .bits (NativeInput.hostBytes p)[byte.offset]
    else other byte
  else other byte

def initial (p : Params) (a b : Tid → Word) (other : InitialMemory) : InitialMemory :=
  fun byte=>(((inputWrites a b).find? (fun item=>item.1==byte)).map Prod.snd).getD
    (parameterBase p other byte)

theorem raw_input_normalized (p : Params) (buffer : Buffer) (input : Tid → Word) :
    Source.nativeGlobalBufferBytes (inputBuffer p buffer input)=
      .ok (List.ofFn (inputValue input)) := by
  have checked:=Source.nativeGlobalBufferBytes_raw
    (BitVec.ofNat 64 (p.base buffer)) (inputBytes input)
  have same : (inputBytes input).map SymbolicByte.bits=List.ofFn (inputValue input) := by
    simp only [inputBytes,List.map_ofFn]
    rfl
  exact checked.trans (congrArg Except.ok same)

theorem native_buffer_writes (p : Params) (buffer : Buffer) (input : Tid → Word)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8≤p.base last ∨ p.base last+8≤p.base first) :
    Source.nativeGlobalBufferWrites (memory p) 0 (inputBuffer p buffer input)=
      .ok (bufferWrites (allocation buffer) input) := by
  have pre:=pre_initialFor p input input (fun _=>.bits 0) noWrap aligned disjoint
  have baseSmall : p.base buffer<2^64 := by have :=noWrap buffer;omega
  apply Source.nativeGlobalBufferWrites_of_normalized (memory p) 0
    (inputBuffer p buffer input) (List.ofFn (inputValue input))
    (fun i=>⟨allocation buffer,i.val⟩) (raw_input_normalized p buffer input)
  · simpa only [inputBuffer,inputBytes,List.length_ofFn,memory,AddressWidths.forSpace,
      AddressWidth.bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt baseSmall] using noWrap buffer
  · intro i
    have bound : i.val<8 := by simpa only [List.length_ofFn] using i.isLt
    have mapped:=pre_buffer_layout p (initialFor p input input (fun _=>.bits 0))
      input input pre buffer i.val bound
    simpa only [inputBuffer,BitVec.ofNat_add] using mapped

theorem input_keys_unique (a b : Tid → Word) :
    ((inputWrites a b).map Prod.fst).Nodup := by
  simp only [inputWrites,bufferWrites,List.map_append,List.map_ofFn]
  change ((List.ofFn fun i : Fin 8=>(⟨0,i.val⟩ : PhysicalByte))++
    (List.ofFn fun i : Fin 8=>(⟨1,i.val⟩ : PhysicalByte))).Nodup
  decide

theorem native_input_writes (p : Params) (a b : Tid → Word)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8≤p.base last ∨ p.base last+8≤p.base first) :
    Source.nativeGlobalInputWrites (memory p) 0 (inputBuffers p a b)=
      .ok (inputWrites a b) := by
  have left:=native_buffer_writes p .a a noWrap aligned disjoint
  have right:=native_buffer_writes p .b b noWrap aligned disjoint
  apply Source.nativeGlobalInputWrites_of_groups (memory p) 0 (inputBuffers p a b)
    [bufferWrites 0 a,bufferWrites 1 b]
  · simp only [inputBuffers,List.mapM_cons,List.mapM_nil,left,right,allocation,
      bind,Except.bind,pure,Except.pure]
  · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,inputWrites] using input_keys_unique a b

theorem native_inputs_initialized (p : Params) (a b : Tid → Word) (other : InitialMemory)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8≤p.base last ∨ p.base last+8≤p.base first) :
    Source.initializeNativeGlobalInputs (memory p) 0 (parameterBase p other)
      (inputBuffers p a b)=.ok (initial p a b other) :=
  Source.initializeNativeGlobalInputs_of_writes (memory p) 0 (parameterBase p other)
    (inputBuffers p a b) (inputWrites a b) (native_input_writes p a b noWrap aligned disjoint)

theorem input_value_at (input : Tid → Word) (t : Tid) (i : Fin 4) :
    inputValue input ⟨4*t.val+i.val,by have :=t.isLt;have :=i.isLt;omega⟩=
      integerBytes 4 (input t) i := by
  have ht:=t.isLt
  have hi:=i.isLt
  have quotient : (4*t.val+i.val)/4=t.val := by omega
  have remainder : (4*t.val+i.val)%4=i.val := by omega
  simp only [inputValue]
  congr 1
  · congr 1
    exact Fin.ext quotient
  · exact Fin.ext remainder

theorem parameter_base_at (p : Params) (other : InitialMemory) (i : Fin 24) :
    parameterBase p other ⟨3,i.val⟩=parameterByte p i := by
  simp only [parameterBase,NativeInput.hostBytes,List.length_ofFn,ite_true,
    dite_eq_left i.isLt,List.getElem_ofFn]
  rfl

/-- An arbitrary input word reaches its original allocation, not a callback or
a premise asserting that the data loads return the intended values. -/
theorem original_pre_from_native_inputs (p : Params) (a b : Tid → Word) (other : InitialMemory)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8≤p.base last ∨ p.base last+8≤p.base first) :
    Pre p (initial p a b other) a b := by
  have checked:=native_input_writes p a b noWrap aligned disjoint
  have initialized:=native_inputs_initialized p a b other noWrap aligned disjoint
  refine ⟨noWrap,aligned,disjoint,?_,?_,?_⟩
  · intro buffer i
    have outside : (⟨3,8*parameterIndex buffer+i.val⟩ : PhysicalByte)∉
        (inputWrites a b).map Prod.fst := by
      simp only [inputWrites,bufferWrites,List.map_append,List.map_ofFn,List.mem_append,
        List.mem_ofFn]
      simp
    rw [Source.initializeNativeGlobalInputs_frame (memory p) 0 (parameterBase p other)
      (initial p a b other) (inputBuffers p a b) (inputWrites a b) _ checked initialized outside]
    have hi:=i.isLt
    have total : 8*parameterIndex buffer+i.val<24 := by
      cases buffer <;> simp only [parameterIndex] <;> omega
    rw [parameter_base_at p other ⟨8*parameterIndex buffer+i.val,total⟩]
    cases buffer <;>
      simp only [parameterByte,parameterIndex,parameterPointer,Params.base,
        Nat.mul_zero,Nat.mul_one,Nat.zero_add,
        show i.val/8=0 from by omega,show (8+i.val)/8=1 from by omega,
        show (16+i.val)/8=2 from by omega,
        show i.val%8=i.val from by omega,show (8+i.val)%8=i.val from by omega,
        show (16+i.val)%8=i.val from by omega] <;> rfl

  · intro t i
    apply Source.initializeNativeGlobalInputs_at_written (memory p) 0 (parameterBase p other)
      (initial p a b other) (inputBuffers p a b) (inputWrites a b) _ _ checked initialized
    apply List.mem_append_left
    apply List.mem_ofFn.mpr
    refine ⟨⟨4*t.val+i.val,by have :=t.isLt;have :=i.isLt;omega⟩,?_⟩
    exact Prod.ext rfl (input_value_at a t i)
  · intro t i
    apply Source.initializeNativeGlobalInputs_at_written (memory p) 0 (parameterBase p other)
      (initial p a b other) (inputBuffers p a b) (inputWrites a b) _ _ checked initialized
    apply List.mem_append_right
    apply List.mem_ofFn.mpr
    refine ⟨⟨4*t.val+i.val,by have :=t.isLt;have :=i.isLt;omega⟩,?_⟩
    exact Prod.ext rfl (input_value_at b t i)

theorem native_source_launch (p : Params) (profile : MachineProfile)
    (a b : Tid → Word) (other : InitialMemory)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8≤p.base last ∨ p.base last+8≤p.base first) :
    Source.decodeNativeInputSourceLaunch Kernels.TwoThreadAdd.Source.module
      parameterSymbols {} geometry profile (memory p) (parameterBase p other)
      (NativeInput.hostBytes p) (inputBuffers p a b)=
      .ok (kernel p profile (initial p a b other)) := by
  apply Source.decodeNativeInputSourceLaunch_of_checks
  · exact native_inputs_initialized p a b other noWrap aligned disjoint
  · exact NativeInput.native_source_launch_decoded p profile (initial p a b other)

theorem native_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (a b : Tid → Word) (other : InitialMemory)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8≤p.base last ∨ p.base last+8≤p.base first) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.TwoThreadAdd.Source.module
        parameterSymbols {} geometry profile (memory p) (parameterBase p other)
        (NativeInput.hostBytes p) (inputBuffers p a b)=.ok launched ∧
      Pre p launched.initial a b ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete → Post a b e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=original_pre_from_native_inputs p a b other noWrap aligned disjoint
  refine ⟨kernel p profile (initial p a b other),
    native_source_launch p profile a b other noWrap aligned disjoint,pre,?_,?_⟩
  · exact fun e consistent complete=>
      universal_correctness p profile (initial p a b other) a b pre e consistent complete
  · exact joint_nonvacuity p profile (initial p a b other) a b pre

theorem native_pre_satisfiable (profile : MachineProfile) (a b : Tid → Word)
    (other : InitialMemory) :
    ∃ p launched,
      Source.decodeNativeInputSourceLaunch Kernels.TwoThreadAdd.Source.module
        parameterSymbols {} geometry profile (memory p) (parameterBase p other)
        (NativeInput.hostBytes p) (inputBuffers p a b)=.ok launched ∧
      Pre p launched.initial a b ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete → Post a b e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=demo_pre a b other
  obtain ⟨launched,decoded,original,correct,nonvacuous⟩:=
    native_correctness_and_nonvacuity demoParams profile a b other pre.noWrap pre.aligned pre.disjoint
  exact ⟨demoParams,launched,decoded,original,correct,nonvacuous⟩

#print axioms native_buffer_writes
#print axioms original_pre_from_native_inputs
#print axioms native_source_launch
#print axioms native_correctness_and_nonvacuity
#print axioms native_pre_satisfiable
end
end TwoThreadAdd.Unified.NativeMemory
