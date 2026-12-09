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

/-- Each stage uses the same unified Consistent and actual Complete predicate
as standalone kernels. The recursive input is precisely head.observe. -/
inductive SequentialHistory : List SequentialStage → InitialMemory → InitialMemory → Type
  | nil (initial : InitialMemory) : SequentialHistory [] initial initial
  | cons {stage : SequentialStage} {rest : List SequentialStage}
      {initial final : InitialMemory}
      (head : ObservedExecution (stage.launch initial))
      (consistent : Consistent head) (complete : head.execution.Complete)
      (tail : SequentialHistory rest head.observe final) :
      SequentialHistory (stage::rest) initial final

/-- The public execution object always carries the checked stream plan;
unsupported tensor-map handoff and incompatible global layouts cannot enter
by omitting a side condition from a later proof. -/
structure SequentialExecution (stages : List SequentialStage)
    (initial final : InitialMemory) where
  plan : SequentialPlan stages
  history : SequentialHistory stages initial final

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

/-- Specifications are proof obligations for the unchanged actual stage;
they are not execution fields or oracle constraints. -/
structure SequentialStageContract (stage : SequentialStage)
    (pre post : InitialMemory → Prop) : Prop where
  correct : ∀ initial,pre initial → ∀ e : ObservedExecution (stage.launch initial),
    Consistent e → e.execution.Complete → post e.observe
  nonvacuous : ∀ initial,pre initial →
    ∃ e : ObservedExecution (stage.launch initial),Consistent e ∧ e.execution.Complete

/-- Intermediate assertions are used only to compose verified contracts. -/
inductive SequentialDerivation :
    List SequentialStage → (InitialMemory → Prop) → (InitialMemory → Prop) → Prop
  | nil (predicate : InitialMemory → Prop) : SequentialDerivation [] predicate predicate
  | cons {stage : SequentialStage} {rest : List SequentialStage}
      {pre middle post : InitialMemory → Prop}
      (head : SequentialStageContract stage pre middle)
      (tail : SequentialDerivation rest middle post) :
      SequentialDerivation (stage::rest) pre post

private theorem SequentialDerivation.history_correct
    {stages : List SequentialStage} {pre post : InitialMemory → Prop}
    (derivation : SequentialDerivation stages pre post)
    {initial final : InitialMemory} (hpre : pre initial)
    (execution : SequentialHistory stages initial final) : post final := by
  induction derivation generalizing initial final with
  | nil predicate => cases execution;exact hpre
  | cons head tail ih =>
    cases execution with
    | cons e hc he tailExecution =>
      exact ih (head.correct initial hpre e hc he) tailExecution

theorem SequentialDerivation.universal_correctness
    {stages : List SequentialStage} {pre post : InitialMemory → Prop}
    (derivation : SequentialDerivation stages pre post)
    {initial final : InitialMemory} (hpre : pre initial)
    (execution : SequentialExecution stages initial final) : post final :=
  derivation.history_correct hpre execution.history

theorem SequentialDerivation.nonvacuity
    {stages : List SequentialStage} {pre post : InitialMemory → Prop}
    (derivation : SequentialDerivation stages pre post) (plan : SequentialPlan stages)
    (initial : InitialMemory) (hpre : pre initial) :
    ∃ final,Nonempty (SequentialExecution stages initial final) ∧ post final := by
  induction derivation generalizing initial with
  | nil predicate => exact ⟨initial,⟨⟨plan,.nil initial⟩⟩,hpre⟩
  | cons head tail ih =>
    obtain ⟨e,hc,he⟩:=head.nonvacuous initial hpre
    obtain ⟨final,⟨tailExecution⟩,hpost⟩:=
      ih plan.tail e.observe (head.correct initial hpre e hc he)
    exact ⟨final,⟨⟨plan,.cons e hc he tailExecution.history⟩⟩,hpost⟩

/-- Public pipeline closure uses the entire static stream plan.
Existence is for every admissible initial map, not only one fixture. -/
theorem SequentialDerivation.correctness_and_nonvacuity
    {stages : List SequentialStage} {pre post : InitialMemory → Prop}
    (derivation : SequentialDerivation stages pre post) (plan : SequentialPlan stages)
    (initial : InitialMemory) (hpre : pre initial) :
    (∀ final,SequentialExecution stages initial final → post final) ∧
      ∃ final,Nonempty (SequentialExecution stages initial final) ∧ post final :=
  ⟨fun _ execution=>derivation.universal_correctness hpre execution,
    derivation.nonvacuity plan initial hpre⟩

#print axioms SequentialStage.input_global
#print axioms SequentialStage.input_parameter
#print axioms SequentialStage.input_private
#print axioms SequentialPlan.tail
#print axioms SequentialPlan.tensormap_requires_entry_protocol
#print axioms SequentialPlan.tensormap_execution
#print axioms SequentialStage.protocol_rejected_of_nonentry
#print axioms SequentialPlan.global_handoff
#print axioms SequentialDerivation.universal_correctness
#print axioms SequentialDerivation.nonvacuity
#print axioms SequentialDerivation.correctness_and_nonvacuity

end PTX.Model
