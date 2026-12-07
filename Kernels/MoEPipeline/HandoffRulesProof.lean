import Kernels.MoEPipeline.ConfigurationProof
namespace MoEPipeline
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def StageHasArena (stage : SequentialStage) (arena : Arena) : Prop :=
  ∀ device offset,stage.memory.layout ⟨.global device,offset⟩=arena.globalLayout ⟨.global device,offset⟩

def StageParametersPrivate (stage : SequentialStage) : Prop :=
  ∀ device grid offset byte,
    stage.memory.layout ⟨.kernelParam device grid,offset⟩=some byte → byte.allocation=3

theorem routing_parameter_allocation (cfg : Config) (profile : MachineProfile) :
    StageParametersPrivate (routing cfg profile) := by
  intro device grid offset byte resolved
  simp only [routing,routingStage,MoERouting.memory] at resolved
  split at resolved
  · exact congrArg PhysicalByte.allocation (Option.some.inj resolved).symm
  · cases resolved

theorem experts_parameter_allocation (cfg : Config) (profile : MachineProfile) :
    StageParametersPrivate (experts cfg profile) := by
  intro device grid offset byte resolved
  simp only [experts,expertStage,MoEExperts.memory] at resolved
  split at resolved
  · exact congrArg PhysicalByte.allocation (Option.some.inj resolved).symm
  · cases resolved

theorem combine_parameter_allocation (cfg : Config) (profile : MachineProfile) :
    StageParametersPrivate (combine cfg profile) := by
  intro device grid offset byte resolved
  simp only [combine,combineStage,MoECombine.memory] at resolved
  split at resolved
  · exact congrArg PhysicalByte.allocation (Option.some.inj resolved).symm
  · cases resolved

theorem stage_buffer_not_parameter (stage : SequentialStage)
    (privateParameters : StageParametersPrivate stage) (buffer : Buffer)
    (offset : Nat) : ¬stage.entryParameterByte ⟨allocation buffer,offset⟩ := by
  rintro ⟨parameterOffset,resolved⟩
  exact allocation_not_parameter buffer (privateParameters _ _ _ _ resolved)

theorem stage_buffer_resolved (stage : SequentialStage) (arena : Arena) (valid : arena.Valid)
    (same : StageHasArena stage arena) (buffer : Buffer) (delta : Fin (arena.byteLength buffer)) :
    stage.memory.layout ⟨.global arena.device,BitVec.ofNat 64 ((arena.pointer buffer).toNat+delta.val)⟩=
      some ⟨allocation buffer,delta.val⟩:=by
  rw [same]
  exact arena.layout_buffer_byte valid buffer delta.val delta.isLt

theorem stage_input_buffer_byte (stage : SequentialStage) (arena : Arena) (valid : arena.Valid)
    (same : StageHasArena stage arena) (privateParameters : StageParametersPrivate stage) (incoming : InitialMemory)
    (buffer : Buffer) (delta : Fin (arena.byteLength buffer)) :
    (stage.launch incoming).initial ⟨allocation buffer,delta.val⟩=incoming ⟨allocation buffer,delta.val⟩:=
  stage.input_global incoming arena.device
    (BitVec.ofNat 64 ((arena.pointer buffer).toNat+delta.val)) ⟨allocation buffer,delta.val⟩
    (stage_buffer_resolved stage arena valid same buffer delta)
    (stage_buffer_not_parameter stage privateParameters buffer delta.val)

theorem stage_parameter_private (stage : SequentialStage) (arena : Arena)
    (same : StageHasArena stage arena) (offset : Nat) : ¬stage.globalByte ⟨3,offset⟩:=by
  rintro ⟨device,address,resolved⟩
  have global : arena.globalLayout ⟨.global device,address⟩=some ⟨3,offset⟩:=
    (same device address).symm.trans resolved
  exact arena.global_not_parameter device address ⟨3,offset⟩ global rfl

theorem stage_input_parameter (stage : SequentialStage) (arena : Arena)
    (same : StageHasArena stage arena) (incoming : InitialMemory)
    (length : Nat) (image : Fin length → SymbolicByte)
    (privateBytes : ∀ byte : Fin length,stage.privateInitial ⟨3,byte.val⟩=image byte)
    (byte : Fin length) : (stage.launch incoming).initial ⟨3,byte.val⟩=image byte:=by
  rw [stage.input_private incoming ⟨3,byte.val⟩ (stage_parameter_private stage arena same byte.val)]
  exact privateBytes byte

theorem actual_buffer_handoff (first second : SequentialStage) (arena : Arena) (valid : arena.Valid)
    (firstArena : StageHasArena first arena) (secondArena : StageHasArena second arena)
    (secondParameters : StageParametersPrivate second) (initial : InitialMemory) (head : ObservedExecution (first.launch initial))
    (buffer : Buffer) (delta : Fin (arena.byteLength buffer)) :
    (second.launch head.observe).initial ⟨allocation buffer,delta.val⟩=
      head.observed ⟨allocation buffer,delta.val⟩:=by
  rw [stage_input_buffer_byte second arena valid secondArena secondParameters head.observe buffer delta]
  exact head.observe_allocated arena.device
    (BitVec.ofNat 64 ((arena.pointer buffer).toNat+delta.val)) ⟨allocation buffer,delta.val⟩
    (stage_buffer_resolved first arena valid firstArena buffer delta)

theorem routing_input_parameter (cfg : Config) (profile : MachineProfile) (incoming : InitialMemory) (byte : Fin 28) :
    (routing cfg profile).input incoming ⟨3,byte.val⟩=MoERouting.parameterByte (routingParams cfg) byte:=
  stage_input_parameter (routing cfg profile) cfg.arena (routing_global_layout cfg profile) incoming
    28 (MoERouting.parameterByte (routingParams cfg)) (fun b=>privateABI_byte _ _ b) byte
theorem experts_input_parameter (cfg : Config) (profile : MachineProfile) (incoming : InitialMemory) (byte : Fin 60) :
    (experts cfg profile).input incoming ⟨3,byte.val⟩=MoEExperts.parameterByte (expertParams cfg) byte:=
  stage_input_parameter (experts cfg profile) cfg.arena (experts_global_layout cfg profile) incoming
    60 (MoEExperts.parameterByte (expertParams cfg)) (fun b=>privateABI_byte _ _ b) byte
theorem combine_input_parameter (cfg : Config) (profile : MachineProfile) (incoming : InitialMemory) (byte : Fin 32) :
    (combine cfg profile).input incoming ⟨3,byte.val⟩=MoECombine.parameterByte (combineParams cfg) byte:=
  stage_input_parameter (combine cfg profile) cfg.arena (combine_global_layout cfg profile) incoming
    32 (MoECombine.parameterByte (combineParams cfg)) (fun b=>privateABI_byte _ _ b) byte

#print axioms routing_parameter_allocation
#print axioms experts_parameter_allocation
#print axioms combine_parameter_allocation
#print axioms stage_buffer_not_parameter
#print axioms stage_buffer_resolved
#print axioms stage_input_buffer_byte
#print axioms stage_parameter_private
#print axioms stage_input_parameter
#print axioms actual_buffer_handoff
#print axioms routing_input_parameter
#print axioms experts_input_parameter
#print axioms combine_input_parameter
end MoEPipeline
