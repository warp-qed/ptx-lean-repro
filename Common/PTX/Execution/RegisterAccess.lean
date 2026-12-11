import Common.PTX.Execution.Execution

namespace PTX.Model

structure RegisterFootprint where
  reads : List Register := []
  writes : List Register := []
  deriving DecidableEq, Repr

def Operand.registers : Operand → List Register
  | .register r => [r]
  | _ => []

def MemoryOperand.registers (address : MemoryOperand) : List Register :=
  address.base.registers

def operandTupleRegisters {n : Nat} (operands : Fin n → Operand) : List Register :=
  (List.finRange n).flatMap (fun i => (operands i).registers)

def optionalOperandRegisters (operand : Option Operand) : List Register :=
  operand.toList.flatMap Operand.registers

def ScalarOpcode.registerFootprint : ScalarOpcode → RegisterFootprint
  | .move _ dst source | .integerConvert _ dst source => ⟨source.registers, [dst]⟩
  | .integerBinary _ _ _ dst a b => ⟨a.registers ++ b.registers, [dst]⟩
  | .integerUnary _ _ dst source => ⟨source.registers, [dst]⟩
  | .shift _ _ _ dst a count => ⟨a.registers ++ count.registers, [dst]⟩
  | .product _ _ _ dst a b => ⟨a.registers ++ b.registers, [dst]⟩
  | .integerMad _ _ _ dst a b c => ⟨a.registers ++ b.registers ++ c.registers, [dst]⟩
  | .realUnary _ _ _ dst source => ⟨source.registers, [dst]⟩
  | .realBinary _ _ _ dst a b => ⟨a.registers ++ b.registers, [dst]⟩
  | .realFma _ _ dst a b c => ⟨a.registers ++ b.registers ++ c.registers, [dst]⟩
  | .compare _ _ dst complement a b combine =>
      ⟨a.registers ++ b.registers ++ combine.toList.map (fun pair => pair.2.register),
        dst :: complement.toList⟩
  | .select _ dst a b predicate => ⟨a.registers ++ b.registers ++ [predicate.register], [dst]⟩
  | .predicateBinary _ dst a b => ⟨[a.register, b.register], [dst]⟩
  | .branch _ | .exit => ⟨[], []⟩

def MBarrierInstruction.registerFootprint (spec : MBarrierInstruction) : RegisterFootprint :=
  let address := spec.address.registers
  match spec.opcode with
  | .initialize _ count => ⟨address ++ count.registers, []⟩
  | .invalidate => ⟨address, []⟩
  | .arrive count _ tx _ tokenDst =>
      ⟨address ++ count.registers ++ optionalOperandRegisters tx, tokenDst.toList⟩
  | .expectTx count | .completeTx count => ⟨address ++ count.registers, []⟩
  | .wait _ _ target dst report _ timeHint =>
      ⟨address ++ target.registers ++ optionalOperandRegisters timeHint,
        dst :: report.toList.flatMap (fun pair => [pair.1, pair.2])⟩


def WgmmaInstruction.parameterRegisters (spec : WgmmaInstruction) : List Register :=
  let aDescriptor := match spec.a with
    | .shared descriptor _ => [descriptor]
    | .registers _ => []
  aDescriptor ++ [spec.b] ++ spec.scaleD.registers

def WgmmaInstruction.fragmentRegisters (spec : WgmmaInstruction) : List Register :=
  match spec.a with
  | .registers fragments => (List.finRange 4).map fragments
  | .shared .. => []

def WgmmaInstruction.destinationRegisters (spec : WgmmaInstruction) : List Register :=
  (List.finRange spec.n.accumulators).map spec.destination

/-- Width conversion changes the value representation, not which incoming
architectural registers are read or which destinations are written. -/
def RegisterMemoryOpcode.registerFootprint : RegisterMemoryOpcode → RegisterFootprint
  | .load spec=>⟨spec.load.address.registers,[spec.load.dst]⟩
  | .store spec=>⟨spec.store.address.registers++spec.store.value.registers,[]⟩
  | .vectorLoad spec=>⟨spec.load.address.registers,
      (List.finRange spec.load.count.lanes).map spec.load.destination⟩
  | .vectorStore spec=>⟨spec.store.address.registers++operandTupleRegisters spec.store.source,[]⟩

/-- Operand/register-use metadata of the same Opcode evaluated by the unified
step. It is not a second interpreter and does not compute memory values.
Successful instructions only are used below; faulting prefixes are not assigned
invented completed register writes. -/
def Opcode.registerFootprint : Opcode → RegisterFootprint
  | .registerMemory spec=>spec.registerFootprint
  | .scalar scalarOpcode => scalarOpcode.registerFootprint
  | .wgmma spec => ⟨spec.parameterRegisters ++ spec.fragmentRegisters, spec.destinationRegisters⟩
  | .cvtaParam spec => ⟨spec.source.registers,[spec.dst]⟩
  | .addressConversion spec => ⟨spec.source.registers,[spec.dst]⟩
  | .realConversion spec => ⟨spec.source.registers,[spec.dst]⟩
  | .load spec => ⟨spec.address.registers, [spec.dst]⟩
  | .store spec => ⟨spec.address.registers ++ spec.value.registers, []⟩
  | .vectorLoad spec => ⟨spec.address.registers,(List.finRange spec.count.lanes).map spec.destination⟩
  | .vectorStore spec => ⟨spec.address.registers ++ operandTupleRegisters spec.source,[]⟩
  | .atomic spec => ⟨spec.address.registers ++ spec.argument.registers ++
      optionalOperandRegisters spec.replacement, spec.dst.toList⟩
  | .shuffle spec => ⟨spec.input.registers ++ spec.offset.registers ++
      spec.clamp.registers ++ spec.members.registers, spec.dst :: spec.predicateDst.toList⟩
  | .mbarrier spec => spec.registerFootprint
  | .cpAsync spec =>
      let extent := match spec.extent with
        | .full => []
        | .bytes operand => operand.registers
        | .ignore predicate => [predicate.register]
      ⟨spec.source.registers ++ spec.destination.registers ++ extent, []⟩
  | .bulkCopy spec => ⟨spec.source.registers ++ spec.destination.registers ++
      spec.size.registers ++ spec.barrier.toList.flatMap (fun pair => pair.2.registers) ++
      optionalOperandRegisters spec.cachePolicy, []⟩
  | .copyMBarrier spec => ⟨spec.address.registers, []⟩
  | .tensorMapReplace spec => ⟨spec.address.registers ++ spec.newBase.registers,[]⟩
  | .tma2D spec => ⟨spec.tensorMap.registers ++ spec.x.registers ++ spec.y.registers ++
      spec.destination.registers ++ spec.barrier.registers ++
      optionalOperandRegisters spec.cachePolicy, []⟩
  | .mma16816 spec => ⟨operandTupleRegisters spec.a ++ operandTupleRegisters spec.b ++
      operandTupleRegisters spec.accumulator, (List.finRange 4).map spec.destination⟩
  | .ldMatrix spec => ⟨spec.address.registers,
      (List.finRange spec.count.registers).map spec.destination⟩
  | .barrier spec => ⟨spec.resource.registers ++ optionalOperandRegisters spec.count, []⟩
  | .proxyFence (.tensormapAcquire _ address) => ⟨address.registers, []⟩
  | .proxyFence _ => ⟨[], []⟩
  | .asyncCommit _ | .asyncWait _ | .copyWaitAll | .wgmmaFence |
      .fence .. | .aliasFence => ⟨[], []⟩


/-- Only scale-d=true reads the old accumulator. Descriptor/predicate operands
are ordinary parameters; A fragments and accumulator/result are the async
registers whose lifetimes are protected by WGMMA fence/wait. -/
def Opcode.registerFootprintFor (opcode : Opcode) (state : MachineState) : RegisterFootprint :=
  let accesses := opcode.registerFootprint
  match opcode with
  | .wgmma spec => match state.wgmmaScaleD spec.scaleD with
    | .ok true => ⟨accesses.reads ++ spec.destinationRegisters, accesses.writes⟩
    | _ => accesses
  | _ => accesses

def Opcode.ordinaryRegisterFootprintFor (opcode : Opcode) (state : MachineState) :
    RegisterFootprint :=
  match opcode with
  | .wgmma spec => ⟨spec.parameterRegisters, []⟩
  | _ => opcode.registerFootprintFor state

def guardedRegisterFootprint (guard : Option PredicateOperand) (state : MachineState)
    (accesses : RegisterFootprint) : RegisterFootprint :=
  match guard with
  | none => accesses
  | some predicate => match state.predicate predicate with
    | .ok true => ⟨predicate.register :: accesses.reads, accesses.writes⟩
    | _ => ⟨[predicate.register], []⟩

def Instruction.registerFootprint (instruction : Instruction) (state : MachineState) :
    RegisterFootprint :=
  guardedRegisterFootprint instruction.guard state
    (instruction.opcode.registerFootprintFor state)

def Instruction.ordinaryRegisterFootprint (instruction : Instruction) (state : MachineState) :
    RegisterFootprint :=
  guardedRegisterFootprint instruction.guard state
    (instruction.opcode.ordinaryRegisterFootprintFor state)

structure InstructionRegisterUse where
  pc : Nat
  dynamicInstruction : Nat
  footprint : RegisterFootprint
  ordinaryFootprint : RegisterFootprint
  deriving DecidableEq, Repr

namespace ExecutionCandidate
variable {kernel : KernelLaunch}

/-- Reconstruct one real prefix with the existing unified run/tick. The
finite step index is arbitrary; no fixed trace length is imposed. -/
noncomputable def registerUseAt (e : ExecutionCandidate kernel)
    (thread : ThreadCoord kernel.geometry) (index : Nat) : Option InstructionRegisterUse :=
  if index < e.steps thread then
    let state := MachineState.run kernel.program kernel.geometry thread kernel.profile
      kernel.memory (e.oracle thread) index
    match state.status, kernel.program[state.pc]? with
    | .running, some instruction =>
        let next := MachineState.tick kernel.program kernel.geometry thread kernel.profile
          kernel.memory (e.oracle thread) state
        match next.status with
        | .fault _ => none
        | _ => some ⟨state.pc, state.instruction, instruction.registerFootprint state,
            instruction.ordinaryRegisterFootprint state⟩
    | _, _ => none
  else none

def registerRead (e : ExecutionCandidate kernel) (thread : ThreadCoord kernel.geometry)
    (dynamicInstruction : Nat) (register : Register) : Prop :=
  ∃ index use, e.registerUseAt thread index = some use ∧
    use.dynamicInstruction = dynamicInstruction ∧ register ∈ use.footprint.reads

def registerWrite (e : ExecutionCandidate kernel) (thread : ThreadCoord kernel.geometry)
    (dynamicInstruction : Nat) (register : Register) : Prop :=
  ∃ index use, e.registerUseAt thread index = some use ∧
    use.dynamicInstruction = dynamicInstruction ∧ register ∈ use.footprint.writes


def ordinaryRegisterRead (e : ExecutionCandidate kernel)
    (thread : ThreadCoord kernel.geometry)
    (dynamicInstruction : Nat) (register : Register) : Prop :=
  ∃ index use, e.registerUseAt thread index = some use ∧
    use.dynamicInstruction = dynamicInstruction ∧ register ∈ use.ordinaryFootprint.reads

def ordinaryRegisterWrite (e : ExecutionCandidate kernel)
    (thread : ThreadCoord kernel.geometry)
    (dynamicInstruction : Nat) (register : Register) : Prop :=
  ∃ index use, e.registerUseAt thread index = some use ∧
    use.dynamicInstruction = dynamicInstruction ∧ register ∈ use.ordinaryFootprint.writes

end ExecutionCandidate

theorem register_use_false_guard (state : MachineState)
    (predicate : PredicateOperand) (opcode : Opcode)
    (h : state.predicate predicate = .ok false) :
    (Instruction.mk (some predicate) opcode).registerFootprint state =
      ⟨[predicate.register], []⟩ := by
  simp [Instruction.registerFootprint, guardedRegisterFootprint, h]

theorem operand_register_frame (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (a b : MachineState) (operand : Operand)
    (h : ∀ r ∈ operand.registers, a.registers r = b.registers r) :
    a.operand geometry thread operand = b.operand geometry thread operand := by
  cases operand with
  | register r =>
      have hr := h r (by simp [Operand.registers])
      simp only [MachineState.operand, hr]
  | immediate _ => rfl
  | special _ => rfl

end PTX.Model
