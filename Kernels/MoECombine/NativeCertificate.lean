import Kernels.MoECombine.NativeMemoryProof
import Kernels.MoECombine.NonvacuityProof
import Kernels.MoECombine.PreSatisfiabilityProof
namespace MoECombine.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem native_correctness_and_nonvacuity (p : Params) (profile : MachineProfile) (valid : p.arena.Valid)
    (device : p.launch.device=p.arena.device)
    (firstWords secondWords : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32)
    (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) (other : InitialMemory)
    (firstDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (firstWords j)=some (first j))
    (secondDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (secondWords j)=some (second j))
    (geometryValid : (geometry p).structuralValidity) (gridZ : p.grid.z=1) (blockZ : p.block.z=1)
    (rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y)
    (columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x)
    (rowNoWrap : p.grid.y*p.block.y≤2^32) (columnNoWrap : p.grid.x*p.block.x≤2^32) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.MoECombine.Source.module parameterSymbols {}
        (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
        [inputBuffer p 0 firstWords,inputBuffer p 1 secondWords]=.ok launched ∧
      Pre p launched.initial (realInput p first) (realInput p second) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p (realInput p first) (realInput p second) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=original_pre_from_native_inputs p valid device firstWords secondWords first second other
    firstDecoded secondDecoded geometryValid gridZ blockZ rowsCovered columnsCovered rowNoWrap columnNoWrap
  refine ⟨kernel p profile (initial p first second other),
    native_source_launch p profile valid device firstWords secondWords first second other
      firstDecoded secondDecoded geometryValid,pre,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile _ _ _ pre e consistent complete
  · exact joint_nonvacuity p profile _ _ _ pre

/-- Independent native Pre instance: no correctness/execution existence result
is used to manufacture the input memory. Untouched base memory is arbitrary. -/
theorem native_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.MoECombine.Source.module parameterSymbols {}
        (geometry demoParams) profile (memory demoParams) (parameterBase demoParams other)
        (NativeInput.hostBytes demoParams)
        [inputBuffer demoParams 0 (fun _=>0),inputBuffer demoParams 1 (fun _=>0)]=.ok launched ∧
      Pre demoParams launched.initial (fun _ _=>0) (fun _ _=>0) := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  have metadata:=demo_pre_satisfiable (fun _ _=>0) (fun _ _=>0)
  have source:=native_source_launch demoParams profile metadata.arenaValid metadata.sameDevice
    (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) other (fun _=>zero) (fun _=>zero) metadata.geometry
  have pre:=original_pre_from_native_inputs demoParams metadata.arenaValid metadata.sameDevice
    (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) other (fun _=>zero) (fun _=>zero)
    metadata.geometry metadata.gridZ metadata.blockZ metadata.rowsCovered metadata.columnsCovered
    metadata.rowNoWrap metadata.columnNoWrap
  refine ⟨kernel demoParams profile (initial demoParams (fun _=>0) (fun _=>0) other),source,?_⟩
  have same : realInput demoParams (fun _=>0)=(fun _ _=>0) := by
    funext i j
    change ((0 : ℚ) : ℝ)=0
    exact Rat.cast_zero
  rw [same] at pre
  exact pre

#print axioms native_correctness_and_nonvacuity
#print axioms native_pre_satisfiable
end
end MoECombine.NativeMemory
