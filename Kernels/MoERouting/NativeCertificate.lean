import Kernels.MoERouting.NativeMemoryProof
import Kernels.MoERouting.NonvacuityProof
namespace MoERouting.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual host/device input conversion, the unchanged original Pre,
universal correctness and a same-candidate Consistent+Complete execution. -/
theorem native_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (valid : p.arena.Valid)
    (leftWords rightWords : Fin p.n.toNat → BitVec 32) (left right : Fin p.n.toNat → ℚ)
    (other : InitialMemory)
    (leftDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (leftWords j)=some (left j))
    (rightDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (rightWords j)=some (right j))
    (geometryValid : (geometry p).structuralValidity)
    (coverage : p.n.toNat≤p.grid*p.block) (indexNoWrap : p.grid*p.block≤2^32) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.MoERouting.Source.module parameterSymbols {}
        (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
        [inputBuffer p .score0 leftWords,inputBuffer p .score1 rightWords]=.ok launched ∧
      Pre p launched.initial (fun j=>(left j : ℝ)) (fun j=>(right j : ℝ)) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p (fun j=>(left j : ℝ)) (fun j=>(right j : ℝ)) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=original_pre_from_native_inputs p valid leftWords rightWords left right other
    leftDecoded rightDecoded geometryValid coverage indexNoWrap
  refine ⟨kernel p profile (initial p left right other),
    native_source_launch p profile valid leftWords rightWords left right other
      leftDecoded rightDecoded geometryValid,pre,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile _ _ _ pre e consistent complete
  · exact joint_nonvacuity p profile _ _ _ pre

/-- Concrete finite host/device words exhibit a satisfiable native Pre,
retaining arbitrary untouched memory and any modeled machine profile. -/
theorem native_demo_certificate (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.MoERouting.Source.module parameterSymbols {}
        (geometry demoParams) profile (memory demoParams) (parameterBase demoParams other)
        (NativeInput.hostBytes demoParams)
        [inputBuffer demoParams .score0 (fun _=>0),inputBuffer demoParams .score1 (fun _=>0)]=.ok launched ∧
      Pre demoParams launched.initial (fun _=>0) (fun _=>0) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post demoParams (fun _=>0) (fun _=>0) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  have pre:=demo_pre_satisfiable (fun _=>0) (fun _=>0)
  simpa using native_correctness_and_nonvacuity demoParams profile pre.arenaValid
    (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) other (fun _=>zero) (fun _=>zero)
    pre.geometry pre.coverage pre.indexNoWrap

/-- Independent native Pre satisfiability: this proof invokes only byte-to-Pre
and source-launch construction, never a correctness or nonvacuity theorem. -/
theorem native_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.MoERouting.Source.module parameterSymbols {}
        (geometry demoParams) profile (memory demoParams) (parameterBase demoParams other)
        (NativeInput.hostBytes demoParams)
        [inputBuffer demoParams .score0 (fun _=>0),inputBuffer demoParams .score1 (fun _=>0)]=.ok launched ∧
      Pre demoParams launched.initial (fun _=>0) (fun _=>0) := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  have metadata:=demo_pre_satisfiable (fun _=>0) (fun _=>0)
  have source:=native_source_launch demoParams profile metadata.arenaValid (fun _=>0) (fun _=>0)
    (fun _=>0) (fun _=>0) other (fun _=>zero) (fun _=>zero) metadata.geometry
  have pre:=original_pre_from_native_inputs demoParams metadata.arenaValid (fun _=>0) (fun _=>0)
    (fun _=>0) (fun _=>0) other (fun _=>zero) (fun _=>zero)
    metadata.geometry metadata.coverage metadata.indexNoWrap
  refine ⟨kernel demoParams profile (initial demoParams (fun _=>0) (fun _=>0) other),source,?_⟩
  simpa [kernel] using pre
#print axioms native_pre_satisfiable

#print axioms native_correctness_and_nonvacuity
#print axioms native_demo_certificate
end
end MoERouting.NativeMemory
