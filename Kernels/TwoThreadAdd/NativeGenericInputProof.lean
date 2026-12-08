import Frontend.NativeGenericLaunch
import Kernels.TwoThreadAdd.NativeMemoryProof

namespace TwoThreadAdd.Unified.NativeGenericInput
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def inputBuffer (p : Params) (buffer : Buffer) (input : Tid → Word) :
    Source.NativeGenericGlobalBuffer :=
  ⟨BitVec.ofNat 64 (p.base buffer),NativeMemory.inputBytes input,[]⟩

def inputBuffers (p : Params) (a b : Tid → Word) : List Source.NativeGenericGlobalBuffer :=
  [inputBuffer p .a a,inputBuffer p .b b]

theorem generic_input_classified (p : Params) (buffer : Buffer) (input : Tid → Word)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64) :
    Source.checkNativeGenericGlobalBuffer (memory p) geometry (inputBuffer p buffer input)=
      .ok (NativeMemory.inputBuffer p buffer input) := by
  apply Source.native_generic_global_buffer_of_checks
  · have small : p.base buffer<2^64 := by have :=noWrap buffer;omega
    simpa only [inputBuffer,NativeMemory.inputBytes,List.length_ofFn,memory,
      AddressWidths.forSpace,AddressWidth.bits,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small] using noWrap buffer
  · apply List.all_eq_true.mpr
    intro thread member
    obtain ⟨coord,_,rfl⟩ := List.mem_map.mp member
    apply List.all_eq_true.mpr
    intro index inside
    simp [memory,AddressModel.resolve,AddressModel.matchingWindows,
      AddressModel.directTarget,AddressWidth.truncate,AddressWidths.forSpace,
      AddressWidth.bits,LaunchGeometry.threadId,geometry]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat,BitVec.toNat_add,Nat.add_mod]

theorem generic_buffers_classified (p : Params) (a b : Tid → Word)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64) :
    (inputBuffers p a b).mapM (Source.checkNativeGenericGlobalBuffer (memory p) geometry)=
      .ok (NativeMemory.inputBuffers p a b) := by
  simp only [inputBuffers,NativeMemory.inputBuffers,List.mapM_cons,List.mapM_nil,
    generic_input_classified p .a a noWrap,generic_input_classified p .b b noWrap,
    bind,Except.bind,pure,Except.pure]

theorem generic_source_launch (p : Params) (profile : MachineProfile)
    (a b : Tid → Word) (other : InitialMemory)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8≤p.base last ∨ p.base last+8≤p.base first) :
    Source.decodeNativeGenericInputSourceLaunch Kernels.TwoThreadAdd.Source.module
      parameterSymbols {} geometry profile (memory p) (NativeMemory.parameterBase p other)
      (NativeInput.hostBytes p) (inputBuffers p a b)=
      .ok (kernel p profile (NativeMemory.initial p a b other)) := by
  apply Source.decodeNativeGenericInputSourceLaunch_of_checks
  · exact generic_buffers_classified p a b noWrap
  · exact NativeMemory.native_source_launch p profile a b other noWrap aligned disjoint

/-- Arbitrary actual host pointers/input words reach the SAME original
kernel and original Pre. The adapter supplies no new correctness premise. -/
theorem generic_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (a b : Tid → Word) (other : InitialMemory)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8≤p.base last ∨ p.base last+8≤p.base first) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeGenericInputSourceLaunch Kernels.TwoThreadAdd.Source.module
        parameterSymbols {} geometry profile (memory p) (NativeMemory.parameterBase p other)
        (NativeInput.hostBytes p) (inputBuffers p a b)=.ok launched ∧
      Pre p launched.initial a b ∧
      (∀ execution : ObservedExecution launched,
        Consistent execution → execution.execution.Complete → Post a b execution.observe) ∧
      (∃ execution : ObservedExecution launched,Consistent execution ∧ execution.execution.Complete) := by
  have pre := NativeMemory.original_pre_from_native_inputs p a b other noWrap aligned disjoint
  refine ⟨kernel p profile (NativeMemory.initial p a b other),
    generic_source_launch p profile a b other noWrap aligned disjoint,pre,?_,?_⟩
  · exact fun execution consistent complete =>
      universal_correctness p profile (NativeMemory.initial p a b other) a b pre execution consistent complete
  · exact joint_nonvacuity p profile (NativeMemory.initial p a b other) a b pre

theorem generic_pre_satisfiable (profile : MachineProfile) (a b : Tid → Word)
    (other : InitialMemory) :
    ∃ p launched,
      Source.decodeNativeGenericInputSourceLaunch Kernels.TwoThreadAdd.Source.module
        parameterSymbols {} geometry profile (memory p) (NativeMemory.parameterBase p other)
        (NativeInput.hostBytes p) (inputBuffers p a b)=.ok launched ∧
      Pre p launched.initial a b ∧
      (∀ execution : ObservedExecution launched,
        Consistent execution → execution.execution.Complete → Post a b execution.observe) ∧
      (∃ execution : ObservedExecution launched,Consistent execution ∧ execution.execution.Complete) := by
  have pre := demo_pre a b other
  obtain ⟨launched,decoded,original,correct,nonvacuous⟩ :=
    generic_correctness_and_nonvacuity demoParams profile a b other pre.noWrap pre.aligned pre.disjoint
  exact ⟨demoParams,launched,decoded,original,correct,nonvacuous⟩

#print axioms generic_input_classified
#print axioms generic_source_launch
#print axioms generic_correctness_and_nonvacuity
#print axioms generic_pre_satisfiable
end
end TwoThreadAdd.Unified.NativeGenericInput
