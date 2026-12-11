import Kernels.FlashAttention.NativeMemoryProof
import Kernels.FlashAttention.WitnessClosureProof
namespace FlashAttention.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem native_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (conditions : LayoutConditions p) (data : Inputs p) (valid : data.Valid) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.FlashAttention.Source.module parameterSymbols {}
        (geometry p) profile (memory (initial:=initial p data other) p) (parameterBase p data other)
        (NativeInput.hostBytes p data.scaleWord) (inputBuffers.map (inputBuffer p data))=.ok launched ∧
      Pre p launched.initial (realQ p data) (realK p data) (realV p data) (NativeInput.desiredAlpha data.scale) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p (realQ p data) (realK p data) (realV p data) (NativeInput.desiredAlpha data.scale) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=original_pre_from_native_inputs p conditions data valid other
  refine ⟨kernel p profile (initial p data other),native_source_launch p profile conditions data valid other,pre,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile _ _ _ _ _ pre e consistent complete
  · exact joint_nonvacuity p profile _ _ _ _ _ pre

def zeroInputs (p : Params) : Inputs p:=⟨fun _ _=>0,fun _ _=>0,0,0⟩
theorem zero_inputs_valid (p : Params) : (zeroInputs p).Valid := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  exact ⟨fun _ _=>zero,zero⟩

/-- An independent native source/Pre instance. This proof uses the original
Pre construction only for layout metadata,not correctness or nonvacuity. -/
theorem native_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.FlashAttention.Source.module parameterSymbols {}
        (geometry demoParams) profile (memory (initial:=initial demoParams (zeroInputs demoParams) other) demoParams)
        (parameterBase demoParams (zeroInputs demoParams) other) (NativeInput.hostBytes demoParams 0)
        (inputBuffers.map (inputBuffer demoParams (zeroInputs demoParams)))=.ok launched ∧
      Pre demoParams launched.initial (fun _ _=>0) (fun _ _=>0) (fun _ _=>0) 0 := by
  obtain ⟨old,metadata⟩:=FlashAttention.pre_satisfiable (fun _ _=>0) (fun _ _=>0) (fun _ _=>0) 0
  have conditions:=LayoutConditions.of_pre metadata
  have valid:=zero_inputs_valid demoParams
  have source:=native_source_launch demoParams profile conditions (zeroInputs demoParams) valid other
  have pre:=original_pre_from_native_inputs demoParams conditions (zeroInputs demoParams) valid other
  have qZero : realQ demoParams (zeroInputs demoParams)=(fun _ _=>0) := by
    funext i j;change ((0 : ℚ) : ℝ)=0;exact Rat.cast_zero
  have kZero : realK demoParams (zeroInputs demoParams)=(fun _ _=>0) := by
    funext i j;change ((0 : ℚ) : ℝ)=0;exact Rat.cast_zero
  have vZero : realV demoParams (zeroInputs demoParams)=(fun _ _=>0) := by
    funext i j;change ((0 : ℚ) : ℝ)=0;exact Rat.cast_zero
  have alphaZero : NativeInput.desiredAlpha (zeroInputs demoParams).scale=0:=by simp [NativeInput.desiredAlpha,zeroInputs]
  rw [qZero,kZero,vZero,alphaZero] at pre
  exact ⟨kernel demoParams profile (initial demoParams (zeroInputs demoParams) other),source,pre⟩

#print axioms native_correctness_and_nonvacuity
#print axioms native_pre_satisfiable
end
end FlashAttention.NativeMemory
