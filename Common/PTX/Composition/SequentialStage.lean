import Common.PTX.Composition.SequentialEntryProtocol

namespace PTX.Model

/-- A launch has its own ABI/private initialization. Global bytes are supplied
by the actual output of the preceding launch, not by a kernel postcondition. -/
structure SequentialStage where
  program : List Instruction
  geometry : LaunchGeometry
  profile : MachineProfile
  memory : MemoryEnvironment
  privateInitial : InitialMemory

def SequentialStage.globalByte (stage : SequentialStage) (byte : PhysicalByte) : Prop :=
  ∃ device offset, stage.memory.layout ⟨.global device,offset⟩=some byte

/-- Parameter storage belongs to this launch even when generic/global
addresses alias it. A new host argument image is not persistent global data. -/
def SequentialStage.entryParameterByte (stage : SequentialStage) (byte : PhysicalByte) : Prop :=
  ∃ offset, stage.memory.layout
    ⟨.kernelParam stage.geometry.launch.device stage.geometry.launch.grid,offset⟩=some byte

noncomputable def SequentialStage.input (stage : SequentialStage)
    (incoming : InitialMemory) : InitialMemory := by
  classical
  exact fun byte=>
    if stage.entryParameterByte byte then stage.privateInitial byte
    else if stage.globalByte byte then incoming byte else stage.privateInitial byte

noncomputable def SequentialStage.launch (stage : SequentialStage)
    (incoming : InitialMemory) : KernelLaunch :=
  ⟨stage.program,stage.geometry,stage.profile,stage.memory,stage.input incoming⟩

/-- The legacy branch certifies absence of TMA instructions. The second
branch must classify every complete actual execution for every incoming byte
map, using this launch's immutable entry image. Mutable global tensor maps
remain unsupported; an API boundary does not imply cache refresh. Neither
branch adds a condition to an individual candidate or weakens Consistent. -/
def SequentialStage.noTensorMapTransfers (stage : SequentialStage) : Prop :=
  ∀ instruction ∈ stage.program, match instruction.opcode with
    | .tma2D _=>False
    | _=>True

def SequentialStage.entryTensorMapProtocol (stage : SequentialStage) : Prop :=
  ∀ incoming,∀ e : ExecutionCandidate (stage.launch incoming),
    e.Complete → e.ImmutableEntryTensorMaps

def SequentialStage.protocolSupported (stage : SequentialStage) : Prop :=
  stage.noTensorMapTransfers ∨ stage.entryTensorMapProtocol

/-- The source/control conditions do not require different kernels to use
the same local allocation numbering. Resource-aware admission supplies the
physical identity and actual input handoff checks. -/
def StreamControlPlan (stages : List SequentialStage) : Prop :=
  (stages.map (fun stage=>stage.geometry.launch)).Nodup ∧
  (∀ stage∈stages,stage.protocolSupported) ∧
  ∀ first∈stages,∀ second∈stages,
    first.geometry.launch.device=second.geometry.launch.device

theorem StreamControlPlan.tensormap_requires_entry_protocol {stages : List SequentialStage}
    (plan : StreamControlPlan stages) (stage : SequentialStage) (member : stage∈stages)
    (instruction : Instruction) (hin : instruction∈stage.program) (spec : Tma2DInstruction)
    (opcode : instruction.opcode=.tma2D spec) : stage.entryTensorMapProtocol := by
  rcases plan.2.1 stage member with absent | supported
  · have impossible:=absent instruction hin
    simpa only [opcode] using impossible
  · exact supported

/-- One fixed stream with persistent global allocations. Kernel-local address
spaces and parameter contents need not coincide between launches. Allocation
and deallocation between launches are outside this interface. -/
def SequentialPlan (stages : List SequentialStage) : Prop :=
  (stages.map (fun stage=>stage.geometry.launch)).Nodup ∧
  (∀ stage ∈ stages,stage.protocolSupported) ∧
  ∀ first ∈ stages,∀ second ∈ stages,
    first.geometry.launch.device=second.geometry.launch.device ∧
      ∀ device offset,first.memory.layout ⟨.global device,offset⟩=
        second.memory.layout ⟨.global device,offset⟩

theorem SequentialPlan.control_plan {stages : List SequentialStage}
    (plan : SequentialPlan stages) : StreamControlPlan stages :=
  ⟨plan.1,plan.2.1,fun first hf second hs=>(plan.2.2 first hf second hs).1⟩

theorem SequentialStage.input_global (stage : SequentialStage) (incoming : InitialMemory)
    (device : Nat) (offset : BitVec 64) (byte : PhysicalByte)
    (resolved : stage.memory.layout ⟨.global device,offset⟩=some byte)
    (notParameter : ¬stage.entryParameterByte byte) :
    (stage.launch incoming).initial byte=incoming byte := by
  classical
  simp only [launch,input,if_neg notParameter,
    if_pos (show stage.globalByte byte from ⟨device,offset,resolved⟩)]

theorem SequentialStage.input_parameter (stage : SequentialStage) (incoming : InitialMemory)
    (byte : PhysicalByte) (parameter : stage.entryParameterByte byte) :
    (stage.launch incoming).initial byte=stage.privateInitial byte := by
  classical
  simp only [launch,input,if_pos parameter]

theorem SequentialStage.input_private (stage : SequentialStage) (incoming : InitialMemory)
    (byte : PhysicalByte) (privateByte : ¬stage.globalByte byte) :
    (stage.launch incoming).initial byte=stage.privateInitial byte := by
  classical
  simp only [launch,input,if_neg privateByte]
  split <;> rfl

theorem SequentialPlan.tail {stage : SequentialStage} {rest : List SequentialStage}
    (plan : SequentialPlan (stage::rest)) : SequentialPlan rest := by
  refine ⟨plan.1.of_cons,?_,?_⟩
  · intro s hs;exact plan.2.1 s (List.mem_cons_of_mem stage hs)
  · intro a ha b hb
    exact plan.2.2 a (List.mem_cons_of_mem stage ha) b (List.mem_cons_of_mem stage hb)

/-- A stream containing a TMA instruction must supply the universal
immutable-entry protocol. Merely choosing a particular successful execution
cannot establish support for a global descriptor handoff. -/
theorem SequentialPlan.tensormap_requires_entry_protocol {stages : List SequentialStage}
    (plan : SequentialPlan stages) (stage : SequentialStage) (member : stage ∈ stages)
    (instruction : Instruction) (hin : instruction ∈ stage.program) (spec : Tma2DInstruction)
    (opcode : instruction.opcode=.tma2D spec) : stage.entryTensorMapProtocol := by
  rcases plan.2.1 stage member with absent | supported
  · have impossible:=absent instruction hin
    simpa only [opcode] using impossible
  · exact supported

theorem SequentialPlan.tensormap_execution {stages : List SequentialStage}
    (plan : SequentialPlan stages) (stage : SequentialStage) (member : stage ∈ stages)
    (instruction : Instruction) (hin : instruction ∈ stage.program) (spec : Tma2DInstruction)
    (opcode : instruction.opcode=.tma2D spec) (incoming : InitialMemory)
    (e : ExecutionCandidate (stage.launch incoming)) (complete : e.Complete) :
    e.ImmutableEntryTensorMaps :=
  plan.tensormap_requires_entry_protocol stage member instruction hin spec opcode incoming e complete

/-- A real complete execution outside the immutable-entry protocol is
enough to reject the stage. It cannot be hidden by selecting some other
execution or by relying on the generic API boundary. -/
theorem SequentialStage.protocol_rejected_of_nonentry
    (stage : SequentialStage) (instruction : Instruction) (member : instruction∈stage.program)
    (spec : Tma2DInstruction) (opcode : instruction.opcode=.tma2D spec)
    (incoming : InitialMemory) (e : ExecutionCandidate (stage.launch incoming))
    (complete : e.Complete) (nonentry : ¬e.ImmutableEntryTensorMaps) :
    ¬stage.protocolSupported := by
  intro supported
  rcases supported with absent | entry
  · have impossible:=absent instruction member
    simpa only [opcode] using impossible
  · exact nonentry (entry incoming e complete)

theorem SequentialPlan.global_handoff {first second : SequentialStage}
    {rest : List SequentialStage} (plan : SequentialPlan (first::second::rest))
    (initial : InitialMemory) (head : ObservedExecution (first.launch initial))
    (device : Nat) (offset : BitVec 64) (byte : PhysicalByte)
    (resolved : first.memory.layout ⟨.global device,offset⟩=some byte)
    (notParameter : ¬second.entryParameterByte byte) :
    (second.launch head.observe).initial byte=head.observed byte := by
  have layout:= (plan.2.2 first (by simp) second (by simp)).2 device offset
  have secondResolved : second.memory.layout ⟨.global device,offset⟩=some byte :=
    layout.symm.trans resolved
  rw [second.input_global head.observe device offset byte secondResolved notParameter]
  exact head.observe_allocated device offset byte resolved


end PTX.Model
