import Kernels.MoEPipeline.NativeBuffersProof
import Kernels.MoEPipeline.NativeSourceProof
import Kernels.MoEPipeline.HistoryCorrectnessCertificate
namespace MoEPipeline.NativeInput
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual finite inputs and actual host parameter decoders connect to the
original SAME22 stream certificate. Only the external arrays are initialized;
all raw traces and all original common witnesses remain quantified. -/
theorem native_history_correctness_and_nonvacuity (cfg : Config) (profile : MachineProfile)
    (data : Inputs cfg) (dataValid : data.Valid) (valid : cfg.Valid) (other : InitialMemory) :
    Source.initializeNativeGlobalInputs (inputMemory cfg) cfg.arena.device other
      (inputBuffers.map (inputBuffer cfg data))=.ok (initial cfg data other) ∧
    HostSourceLaunches cfg profile ∧
    InitialSpec cfg (realScores cfg data 0) (realScores cfg data 1) (realTokens cfg data)
      (realWeights cfg data) (initial cfg data other) ∧
    (∀ byte,byte.allocation=2 ∨ byte.allocation=7 ∨ byte.allocation=8 ∨ byte.allocation=9 →
      initial cfg data other byte=other byte) ∧
    (∀ final,∀ trace : SequentialTrace (stages cfg profile) (initial cfg data other) final,
      Consistent (.stream trace historyMemoryPlan) → trace.Complete →
      FinalSpec cfg (realScores cfg data 0) (realScores cfg data 1) (realTokens cfg data)
        (realWeights cfg data) (ExecutionContext.stream trace historyMemoryPlan).observe) ∧
    (∃ final,∃ trace : SequentialTrace (stages cfg profile) (initial cfg data other) final,
      Consistent (.stream trace historyMemoryPlan) ∧ trace.Complete ∧
      FinalSpec cfg (realScores cfg data 0) (realScores cfg data 1) (realTokens cfg data)
        (realWeights cfg data) (ExecutionContext.stream trace historyMemoryPlan).observe) := by
  have pre:=original_initial_spec cfg data dataValid valid.arenaValid other
  have result:=actual_history_correctness_and_nonvacuity cfg profile valid
    (realScores cfg data 0) (realScores cfg data 1) (realTokens cfg data) (realWeights cfg data) _ pre
  exact ⟨native_inputs_initialized cfg data dataValid valid.arenaValid other,
    host_source_launches cfg profile valid,pre,
    initial_preserves_intermediates cfg data dataValid valid.arenaValid other,result⟩

def zeroInputs (cfg : Config) : Inputs cfg:=⟨fun _ _=>0,fun _ _=>0⟩
theorem zero_inputs_valid (cfg : Config) : (zeroInputs cfg).Valid := by
  intro buffer i
  simp [zeroInputs,NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]

/-- Independent stream-entry satisfiability and source construction;does not
invoke correctness,nonvacuity or a selected execution to create initial data. -/
theorem native_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    demoConfig.Valid ∧
    Source.initializeNativeGlobalInputs (inputMemory demoConfig) demoConfig.arena.device other
      (inputBuffers.map (inputBuffer demoConfig (zeroInputs demoConfig)))=
      .ok (initial demoConfig (zeroInputs demoConfig) other) ∧
    HostSourceLaunches demoConfig profile ∧
    InitialSpec demoConfig (fun _=>0) (fun _=>0) (fun _ _=>0) (fun _ _ _=>0)
      (initial demoConfig (zeroInputs demoConfig) other) := by
  have valid:=demo_config_valid
  have dataValid:=zero_inputs_valid demoConfig
  have pre:=original_initial_spec demoConfig (zeroInputs demoConfig) dataValid valid.arenaValid other
  have scoresZero (e : Fin 2) : realScores demoConfig (zeroInputs demoConfig) e=(fun _=>0) := by
    funext i;change ((0 : ℚ) : ℝ)=0;exact Rat.cast_zero
  have tokensZero : realTokens demoConfig (zeroInputs demoConfig)=(fun _ _=>0) := by
    funext i k;change ((0 : ℚ) : ℝ)=0;exact Rat.cast_zero
  have weightsZero : realWeights demoConfig (zeroInputs demoConfig)=(fun _ _ _=>0) := by
    funext e k j;change ((0 : ℚ) : ℝ)=0;exact Rat.cast_zero
  rw [scoresZero,scoresZero,tokensZero,weightsZero] at pre
  exact ⟨valid,native_inputs_initialized demoConfig (zeroInputs demoConfig) dataValid valid.arenaValid other,
    host_source_launches demoConfig profile valid,pre⟩

#print axioms native_history_correctness_and_nonvacuity
#print axioms native_pre_satisfiable
end
end MoEPipeline.NativeInput
