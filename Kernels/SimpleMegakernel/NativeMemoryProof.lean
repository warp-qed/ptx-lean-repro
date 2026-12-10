import Frontend.NativeMemoryRules
import Frontend.NativeLaunch
import Kernels.SimpleMegakernel.NativeInputProof

namespace SimpleMegakernel.Unified.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- These are actual input bytes for the original zero-initialized atomic
counter. Neither ticket order nor any final output is supplied as input. -/
def counterBytes : List (BitVec 8) := List.ofFn (bitBytes 4 (0 : Word))

def counterBuffer (p : Params) : Source.NativeGlobalBuffer :=
  ⟨BitVec.ofNat 64 p.counter,counterBytes,[]⟩

def counterWrites : List (PhysicalByte × SymbolicByte) :=
  List.ofFn fun i : Fin 4=>(⟨0,i.val⟩,integerBytes 4 (0 : Word) i)

def parameterBase (p : Params) (other : InitialMemory) : InitialMemory := fun byte=>
  if byte.allocation=3 then
    if h : byte.offset<(NativeInput.hostBytes p).length then
      .bits (NativeInput.hostBytes p)[byte.offset]
    else other byte
  else other byte

def initial (p : Params) (other : InitialMemory) : InitialMemory := fun byte=>
  ((counterWrites.find? (fun item=>item.1==byte)).map Prod.snd).getD (parameterBase p other byte)

theorem native_counter_writes (p : Params)
    (noWrap : ∀ cell,p.base cell+4≤2^64)
    (aligned : ∀ cell,p.base cell%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+4≤p.base last ∨ p.base last+4≤p.base first) :
    Source.nativeGlobalBufferWrites (memory p) 0 (counterBuffer p)=.ok counterWrites := by
  have pre:=pre_initialFor p (fun _=>.bits 0) noWrap aligned disjoint
  have small : p.counter<2^64:=by have h:=noWrap .counter;change p.counter+4≤2^64 at h;omega
  have raw : Source.nativeGlobalBufferBytes (counterBuffer p)=
      .ok (List.ofFn (integerBytes 4 (0 : Word))) := by
    exact (Source.nativeGlobalBufferBytes_raw _ counterBytes).trans
      (congrArg Except.ok (by simp only [counterBytes,List.map_ofFn];rfl))
  apply Source.nativeGlobalBufferWrites_of_normalized (memory p) 0 (counterBuffer p)
    (List.ofFn (integerBytes 4 (0 : Word))) (fun i=>⟨0,i.val⟩) raw
  · simpa only [counterBuffer,counterBytes,List.length_ofFn,memory,AddressWidths.forSpace,
      AddressWidth.bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Params.base] using noWrap .counter
  · intro i
    have bound : i.val<4:=by simpa only [List.length_ofFn] using i.isLt
    have mapped:=pre_cell_layout p (initialFor p (fun _=>.bits 0)) pre .counter i.val bound
    simpa only [counterBuffer,Params.base,allocation,BitVec.ofNat_add] using mapped

theorem input_keys_unique : (counterWrites.map Prod.fst).Nodup := by decide

theorem native_input_writes (p : Params)
    (noWrap : ∀ cell,p.base cell+4≤2^64)
    (aligned : ∀ cell,p.base cell%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+4≤p.base last ∨ p.base last+4≤p.base first) :
    Source.nativeGlobalInputWrites (memory p) 0 [counterBuffer p]=.ok counterWrites := by
  have checked:=native_counter_writes p noWrap aligned disjoint
  apply Source.nativeGlobalInputWrites_of_groups (memory p) 0 [counterBuffer p] [counterWrites]
  · simp only [List.mapM_cons,List.mapM_nil,checked,bind,Except.bind,pure,Except.pure]
  · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using input_keys_unique

theorem native_inputs_initialized (p : Params) (other : InitialMemory)
    (noWrap : ∀ cell,p.base cell+4≤2^64)
    (aligned : ∀ cell,p.base cell%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+4≤p.base last ∨ p.base last+4≤p.base first) :
    Source.initializeNativeGlobalInputs (memory p) 0 (parameterBase p other) [counterBuffer p]=
      .ok (initial p other) :=
  Source.initializeNativeGlobalInputs_of_writes (memory p) 0 (parameterBase p other)
    [counterBuffer p] counterWrites (native_input_writes p noWrap aligned disjoint)

theorem parameter_base_at (p : Params) (other : InitialMemory) (i : Fin 24) :
    parameterBase p other ⟨3,i.val⟩=parameterByte p i := by
  simp only [parameterBase,NativeInput.hostBytes,List.length_ofFn,ite_true,
    dite_eq_left i.isLt,List.getElem_ofFn]
  rfl

/-- The original Pre is derived from real host/device bytes. The original
geometry,disjointness and bounds remain host allocation obligations. -/
theorem original_pre_from_native_inputs (p : Params) (other : InitialMemory)
    (noWrap : ∀ cell,p.base cell+4≤2^64)
    (aligned : ∀ cell,p.base cell%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+4≤p.base last ∨ p.base last+4≤p.base first) : Pre p (initial p other) := by
  have checked:=native_input_writes p noWrap aligned disjoint
  have initialized:=native_inputs_initialized p other noWrap aligned disjoint
  refine ⟨noWrap,aligned,disjoint,?_,?_⟩
  · intro cell i
    have outside : (⟨3,8*allocation cell+i.val⟩ : PhysicalByte)∉counterWrites.map Prod.fst := by
      simp only [counterWrites,List.map_ofFn,List.mem_ofFn]
      simp
    rw [Source.initializeNativeGlobalInputs_frame (memory p) 0 (parameterBase p other)
      (initial p other) [counterBuffer p] counterWrites _ checked initialized outside]
    have hi:=i.isLt
    have total : 8*allocation cell+i.val<24 := by
      cases cell <;> simp only [allocation] <;> omega
    rw [parameter_base_at p other ⟨8*allocation cell+i.val,total⟩]
    cases cell <;>
      simp only [parameterByte,allocation,parameterPointer,Params.base,
        Nat.mul_zero,Nat.mul_one,Nat.zero_add,
        show i.val/8=0 from by omega,show (8+i.val)/8=1 from by omega,
        show (16+i.val)/8=2 from by omega,
        show i.val%8=i.val from by omega,show (8+i.val)%8=i.val from by omega,
        show (16+i.val)%8=i.val from by omega] <;> rfl
  · intro i
    exact Source.initializeNativeGlobalInputs_at_written (memory p) 0 (parameterBase p other)
      (initial p other) [counterBuffer p] counterWrites ⟨0,i.val⟩ (integerBytes 4 (0 : Word) i)
      checked initialized (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem native_source_launch (p : Params) (profile : MachineProfile) (other : InitialMemory)
    (noWrap : ∀ cell,p.base cell+4≤2^64)
    (aligned : ∀ cell,p.base cell%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+4≤p.base last ∨ p.base last+4≤p.base first) :
    Source.decodeNativeInputSourceLaunch Kernels.SimpleMegakernel.Source.module parameterSymbols {}
      geometry profile (memory p) (parameterBase p other) (NativeInput.hostBytes p) [counterBuffer p]=
      .ok (kernel p profile (initial p other)) := by
  apply Source.decodeNativeInputSourceLaunch_of_checks
  · exact native_inputs_initialized p other noWrap aligned disjoint
  · exact NativeInput.native_source_launch_decoded p profile (initial p other)

theorem native_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (other : InitialMemory)
    (noWrap : ∀ cell,p.base cell+4≤2^64)
    (aligned : ∀ cell,p.base cell%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+4≤p.base last ∨ p.base last+4≤p.base first) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.SimpleMegakernel.Source.module parameterSymbols {}
        geometry profile (memory p) (parameterBase p other) (NativeInput.hostBytes p) [counterBuffer p]=.ok launched ∧
      Pre p launched.initial ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete → Post e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=original_pre_from_native_inputs p other noWrap aligned disjoint
  refine ⟨kernel p profile (initial p other),native_source_launch p profile other noWrap aligned disjoint,pre,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile (initial p other) pre e consistent complete
  · exact joint_nonvacuity p profile (initial p other) pre

theorem native_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ p launched,
      Source.decodeNativeInputSourceLaunch Kernels.SimpleMegakernel.Source.module parameterSymbols {}
        geometry profile (memory p) (parameterBase p other) (NativeInput.hostBytes p) [counterBuffer p]=.ok launched ∧
      Pre p launched.initial ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete → Post e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=demo_pre other
  obtain ⟨launched,decoded,original,correct,nonvacuous⟩:=
    native_correctness_and_nonvacuity demoParams profile other pre.noWrap pre.aligned pre.disjoint
  exact ⟨demoParams,launched,decoded,original,correct,nonvacuous⟩

#print axioms original_pre_from_native_inputs
#print axioms native_source_launch
#print axioms native_correctness_and_nonvacuity
#print axioms native_pre_satisfiable
end
end SimpleMegakernel.Unified.NativeMemory
