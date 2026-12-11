import Kernels.MoEExperts.NativeMemoryProof
import Kernels.MoEExperts.NonvacuityProof
import Kernels.MoEExperts.PreSatisfiabilityProof
namespace MoEExperts.NativeMemory
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem native_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (data : Inputs p) (valid : data.Valid) (arenaValid : p.arena.Valid)
    (device : p.launch.device=p.arena.device) (other : InitialMemory)
    (geometryValid : (geometry p).structuralValidity) (gridZ : p.grid.z=2) (blockZ : p.block.z=1)
    (rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y)
    (columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x)
    (rowNoWrap : p.grid.y*p.block.y≤2^32) (columnNoWrap : p.grid.x*p.block.x≤2^32) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.MoEExperts.Source.module parameterSymbols {}
        (geometry p) profile (memory p) (parameterBase p other) (NativeInput.hostBytes p)
        (inputBuffers.map (inputBuffer p data))=.ok launched ∧
      Pre p launched.initial data.routes (realTokens p data) (realWeights p data) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p data.routes (realTokens p data) (realWeights p data) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  have pre:=original_pre_from_native_inputs p data valid arenaValid device other
    geometryValid gridZ blockZ rowsCovered columnsCovered rowNoWrap columnNoWrap
  refine ⟨kernel p profile (initial p data other),
    native_source_launch p profile data valid arenaValid device other geometryValid,pre,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile _ _ _ _ pre e consistent complete
  · exact joint_nonvacuity p profile _ _ _ _ pre

def zeroInputs (p : Params) : Inputs p := ⟨fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _ _=>0,fun _ _=>0⟩

theorem zero_inputs_valid (p : Params) : (zeroInputs p).Valid := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  exact ⟨fun _=>rfl,fun _=>zero,fun _ _=>zero⟩

/-- Independent native Pre satisfiability: construct inputs/launch directly;
no correctness or execution-existence theorem is used. -/
theorem native_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeInputSourceLaunch Kernels.MoEExperts.Source.module parameterSymbols {}
        (geometry demoParams) profile (memory demoParams) (parameterBase demoParams other)
        (NativeInput.hostBytes demoParams) (inputBuffers.map (inputBuffer demoParams (zeroInputs demoParams)))=
        .ok launched ∧ Pre demoParams launched.initial (fun _=>0) (fun _ _=>0) (fun _ _ _=>0) := by
  have metadata:=demo_pre_satisfiable (fun _=>0) (fun _ _=>0) (fun _ _ _=>0)
  have source:=native_source_launch demoParams profile (zeroInputs demoParams) (zero_inputs_valid demoParams)
    metadata.arenaValid metadata.sameDevice other metadata.geometry
  have pre:=original_pre_from_native_inputs demoParams (zeroInputs demoParams) (zero_inputs_valid demoParams)
    metadata.arenaValid metadata.sameDevice other metadata.geometry metadata.expertGrids metadata.expertBlock
    metadata.rowsCovered metadata.columnsCovered metadata.rowNoWrap metadata.columnNoWrap
  refine ⟨kernel demoParams profile (initial demoParams (zeroInputs demoParams) other),source,?_⟩
  have tokensZero : realTokens demoParams (zeroInputs demoParams)=(fun _ _=>0) := by
    funext i k;change ((0 : ℚ) : ℝ)=0;exact Rat.cast_zero
  have weightsZero : realWeights demoParams (zeroInputs demoParams)=(fun _ _ _=>0) := by
    funext e k j;change ((0 : ℚ) : ℝ)=0;exact Rat.cast_zero
  rw [tokensZero,weightsZero] at pre
  exact pre

#print axioms native_correctness_and_nonvacuity
#print axioms zero_inputs_valid
#print axioms native_pre_satisfiable
end
end MoEExperts.NativeMemory
