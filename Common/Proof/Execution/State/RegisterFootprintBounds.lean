import Common.PTX.Execution.RegisterAccess
namespace PTX.Model

/-- Conservative, state-independent metadata for ordinary accesses. WGMMA
fragments/results remain asynchronous registers rather than ordinary touches. -/
def Opcode.staticOrdinaryRegisterFootprint (opcode : Opcode) : RegisterFootprint :=
  match opcode with
  | .wgmma spec=>⟨spec.parameterRegisters,[]⟩
  | _=>opcode.registerFootprint

theorem ordinary_register_footprint_static (opcode : Opcode) (state : MachineState) :
    opcode.ordinaryRegisterFootprintFor state=opcode.staticOrdinaryRegisterFootprint := by
  cases opcode <;> rfl

def Instruction.ordinaryReadUpper (instruction : Instruction) : List Register :=
  instruction.guard.toList.map PredicateOperand.register ++ instruction.opcode.staticOrdinaryRegisterFootprint.reads
def Instruction.ordinaryWriteUpper (instruction : Instruction) : List Register :=
  instruction.opcode.staticOrdinaryRegisterFootprint.writes

theorem ordinary_read_mem_upper (instruction : Instruction) (state : MachineState) (register : Register)
    (member : register∈(instruction.ordinaryRegisterFootprint state).reads) :
    register∈instruction.ordinaryReadUpper := by
  unfold Instruction.ordinaryRegisterFootprint at member
  rw [ordinary_register_footprint_static] at member
  cases guard : instruction.guard with
  | none=>simpa [guardedRegisterFootprint,Instruction.ordinaryReadUpper,guard] using member
  | some predicate=>
    cases result : state.predicate predicate with
    | error fault=>
      simp [guardedRegisterFootprint,guard,result] at member
      simp [Instruction.ordinaryReadUpper,guard,member]
    | ok value=>
      cases value <;>
        simp_all [guardedRegisterFootprint,Instruction.ordinaryReadUpper]

theorem ordinary_write_mem_upper (instruction : Instruction) (state : MachineState) (register : Register)
    (member : register∈(instruction.ordinaryRegisterFootprint state).writes) :
    register∈instruction.ordinaryWriteUpper := by
  unfold Instruction.ordinaryRegisterFootprint at member
  rw [ordinary_register_footprint_static] at member
  cases guard : instruction.guard with
  | none=>simpa [guardedRegisterFootprint,Instruction.ordinaryWriteUpper,guard] using member
  | some predicate=>
    cases result : state.predicate predicate with
    | error fault=>simp [guardedRegisterFootprint,guard,result] at member
    | ok value=>
      cases value <;>
        simp_all [guardedRegisterFootprint,Instruction.ordinaryWriteUpper]

#print axioms ordinary_register_footprint_static
#print axioms ordinary_read_mem_upper
#print axioms ordinary_write_mem_upper
end PTX.Model
