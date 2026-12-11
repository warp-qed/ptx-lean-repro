import Kernels.MoERouting.NativeAllocationProof
import Kernels.MoEExperts.NativeAllocationProof
import Kernels.MoECombine.NativeAllocationProof
import Kernels.MoEPipeline.NativeCertificate

namespace MoEPipeline.NativeAllocation
open PTX.Model MoEPipeline.NativeInput
noncomputable section

/-- Check the shared arena and the existing input environment before
initializing the five external arrays. Internal stage inputs are not reset. -/
def initializeExternal (cfg : Config) (data : Inputs cfg) (other : InitialMemory) :
    Source.M InitialMemory := do
  let allocatedMemory ← MoEExperts.NativeAllocation.checkedMemory (expertParams cfg)
  Source.initializeNativeGlobalInputs allocatedMemory cfg.arena.device other
    (inputBuffers.map (inputBuffer cfg data))

def decodeRouting (cfg : Config) (profile : MachineProfile) (incoming : InitialMemory) :
    Source.M KernelLaunch := do
  let allocatedMemory ← MoERouting.NativeAllocation.checkedMemory (routingParams cfg)
  Source.decodeNativeParameterSourceLaunch Kernels.MoERouting.Source.module MoERouting.parameterSymbols {}
    (MoERouting.geometry (routingParams cfg)) profile allocatedMemory
    ((routing cfg profile).input incoming) (MoERouting.NativeInput.hostBytes (routingParams cfg))

def decodeExperts (cfg : Config) (profile : MachineProfile) (incoming : InitialMemory) :
    Source.M KernelLaunch := do
  let allocatedMemory ← MoEExperts.NativeAllocation.checkedMemory (expertParams cfg)
  Source.decodeNativeParameterSourceLaunch Kernels.MoEExperts.Source.module MoEExperts.parameterSymbols {}
    (MoEExperts.geometry (expertParams cfg)) profile allocatedMemory
    ((experts cfg profile).input incoming) (MoEExperts.NativeInput.hostBytes (expertParams cfg))

def decodeCombine (cfg : Config) (profile : MachineProfile) (incoming : InitialMemory) :
    Source.M KernelLaunch := do
  let allocatedMemory ← MoECombine.NativeAllocation.checkedMemory (combineParams cfg)
  Source.decodeNativeParameterSourceLaunch Kernels.MoECombine.Source.module MoECombine.parameterSymbols {}
    (MoECombine.geometry (combineParams cfg)) profile allocatedMemory
    ((combine cfg profile).input incoming) (MoECombine.NativeInput.hostBytes (combineParams cfg))

def AllocatedHostSourceLaunches (cfg : Config) (profile : MachineProfile) : Prop :=
  ∀ routeIncoming expertIncoming combineIncoming,
    decodeRouting cfg profile routeIncoming = .ok ((routing cfg profile).launch routeIncoming) ∧
    decodeExperts cfg profile expertIncoming = .ok ((experts cfg profile).launch expertIncoming) ∧
    decodeCombine cfg profile combineIncoming = .ok ((combine cfg profile).launch combineIncoming)

theorem allocated_host_source_launches (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid) :
    AllocatedHostSourceLaunches cfg profile := by
  have routeValid : (routingParams cfg).arena.Valid := by
    rw [routing_arena]
    exact valid.arenaValid
  intro routeIncoming expertIncoming combineIncoming
  obtain ⟨route, expert, combine⟩ :=
    host_source_launches cfg profile valid routeIncoming expertIncoming combineIncoming
  refine ⟨?_, ?_, ?_⟩
  · simpa only [decodeRouting, MoERouting.NativeAllocation.checked_memory_matches (routingParams cfg) routeValid,
      bind, Except.bind] using route
  · simpa only [decodeExperts, MoEExperts.NativeAllocation.checked_memory_matches (expertParams cfg) valid.arenaValid,
      bind, Except.bind] using expert
  · simpa only [decodeCombine, MoECombine.NativeAllocation.checked_memory_matches (combineParams cfg) valid.arenaValid,
      bind, Except.bind] using combine

theorem correctness_and_nonvacuity (cfg : Config) (profile : MachineProfile)
    (data : Inputs cfg) (dataValid : data.Valid) (valid : cfg.Valid) (other : InitialMemory) :
    initializeExternal cfg data other = .ok (initial cfg data other) ∧
    AllocatedHostSourceLaunches cfg profile ∧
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
  obtain ⟨initialized, host, rest⟩ :=
    NativeInput.native_history_correctness_and_nonvacuity cfg profile data dataValid valid other
  refine ⟨?_, allocated_host_source_launches cfg profile valid, rest⟩
  simpa only [initializeExternal, MoEExperts.NativeAllocation.checked_memory_matches (expertParams cfg) valid.arenaValid,
    inputMemory, bind, Except.bind] using initialized

/-- Independent checked stream-entry Pre instance, without final correctness or existence. -/
theorem pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    demoConfig.Valid ∧
    initializeExternal demoConfig (zeroInputs demoConfig) other = .ok (initial demoConfig (zeroInputs demoConfig) other) ∧
    AllocatedHostSourceLaunches demoConfig profile ∧
    InitialSpec demoConfig (fun _=>0) (fun _=>0) (fun _ _=>0) (fun _ _ _=>0)
      (initial demoConfig (zeroInputs demoConfig) other) := by
  obtain ⟨valid, initialized, host, pre⟩ := NativeInput.native_pre_satisfiable profile other
  refine ⟨valid, ?_, allocated_host_source_launches demoConfig profile valid, pre⟩
  simpa only [initializeExternal, MoEExperts.NativeAllocation.checked_memory_matches (expertParams demoConfig) valid.arenaValid,
    inputMemory, bind, Except.bind] using initialized

#print axioms allocated_host_source_launches
#print axioms correctness_and_nonvacuity
#print axioms pre_satisfiable
end
end MoEPipeline.NativeAllocation
