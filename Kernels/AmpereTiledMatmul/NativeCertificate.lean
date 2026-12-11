import Kernels.AmpereTiledMatmul.NativeMemoryProof
import Kernels.AmpereTiledMatmul.Proof
namespace AmpereTiledMatmul.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual36bytehost parameters and both half input arrays yield the original
source launch and Pre; the original universal and same-candidate certificates
are applied unchanged. The native Pre instance below is independent. -/
theorem native_correctness_and_nonvacuity (p : Params) (conditions : LayoutConditions p)
    (profile : MachineProfile)
    (wordsA : Fin (p.elements .a) → BitVec 16) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 16) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsB i)=some (b i)) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.AmpereTiledMatmul.Source.module parameterSymbols ⟨some .f16⟩
        (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
        [inputBuffer p .a wordsA,inputBuffer p .b wordsB]=.ok launched ∧
      Pre p launched.initial (NativeMatrix.realMatrix false p.m.toNat p.k.toNat a)
        (NativeMatrix.realMatrix true p.k.toNat p.n.toNat b) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p (NativeMatrix.realMatrix false p.m.toNat p.k.toNat a)
          (NativeMatrix.realMatrix true p.k.toNat p.n.toNat b) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=original_pre_from_native_inputs p conditions wordsA a wordsB b other decodedA decodedB
  refine ⟨kernel p profile (initial p a b other),
    native_source_launch p conditions profile wordsA a wordsB b other decodedA decodedB,pre,?_,?_⟩
  · exact fun e consistent complete=>Verification.original_pre_correct p profile _ _ _ pre e consistent complete
  · obtain ⟨e,consistent,complete,_⟩:=Witness.original_pre_joint_nonvacuity p profile _ _ _ pre
    exact ⟨e,consistent,complete⟩

/-- A source launch and original Pre from explicit native zero input words.
This certificate is independent of the correctness/nonvacuity theorem. -/
def NativeZeroPreInstance (p : Params) (profile : MachineProfile) (other : InitialMemory) : Prop :=
  ∃ launched : KernelLaunch,
    Source.decodeNativeInputSourceLaunch Kernels.AmpereTiledMatmul.Source.module parameterSymbols ⟨some .f16⟩
      (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
      [inputBuffer p .a (fun _=>0),inputBuffer p .b (fun _=>0)]=.ok launched ∧
    Pre p launched.initial (NativeMatrix.realMatrix false p.m.toNat p.k.toNat (fun _=>0))
      (NativeMatrix.realMatrix true p.k.toNat p.n.toNat (fun _=>0))

theorem native_zero_pre_instance (p : Params) (conditions : LayoutConditions p)
    (profile : MachineProfile) (other : InitialMemory) : NativeZeroPreInstance p profile other := by
  have zero : NativeFloatInput.decodeFinite .f16 (0 : BitVec 16)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  refine ⟨kernel p profile (initial p (fun _=>0) (fun _=>0) other),?_,?_⟩
  · exact native_source_launch p conditions profile (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0)
      other (fun _=>zero) (fun _=>zero)
  · exact original_pre_from_native_inputs p conditions (fun _=>0) (fun _=>0)
      (fun _=>0) (fun _=>0) other (fun _=>zero) (fun _=>zero)

theorem native_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    NativeZeroPreInstance demoParams profile other := by
  obtain ⟨previous,pre⟩:=AmpereTiledMatmul.pre_satisfiable (fun _ _=>0) (fun _ _=>0)
  exact native_zero_pre_instance demoParams (LayoutConditions.of_pre pre) profile other

theorem native_zero_inner_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    NativeZeroPreInstance zeroInnerParams profile other := by
  obtain ⟨previous,pre⟩:=AmpereTiledMatmul.zero_inner_pre_satisfiable (fun _ _=>0) (fun _ _=>0)
  exact native_zero_pre_instance zeroInnerParams (LayoutConditions.of_pre pre) profile other

#print axioms original_pre_from_native_inputs
#print axioms native_source_launch
#print axioms native_correctness_and_nonvacuity
#print axioms native_pre_satisfiable
#print axioms native_zero_inner_pre_satisfiable
end
end AmpereTiledMatmul.NativeMemory
