import Kernels.HopperMatmulParam.FixedTransferInputProof
import Kernels.HopperMatmulParam.LoopTraceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- An actual register invariant, derived from the source entry. It is not
an extra Pre, consistency filter or desired matrix-result assumption. -/
def DescriptorRegisters (p : Params) (state : MachineState) : Prop:=
  ∀ role : Fin 2,state.registers (20+role.val)=some (.bits 64
    (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))

theorem DescriptorRegisters.of_registers {p : Params} {state next : MachineState}
    (known : DescriptorRegisters p state) (registers : next.registers=state.registers) :
    DescriptorRegisters p next:=by
  intro role
  rw [registers]
  exact known role

theorem fixed_entry_descriptor_registers (p : Params) (thread : ThreadCoord (geometry p)) :
    DescriptorRegisters p (fixedEntry p thread):=by
  intro role
  fin_cases role
  · simpa using (fixed_entry_inputs p thread).1
  · simpa using (fixed_entry_inputs p thread).2.1

theorem prefill_entry_descriptor_registers (p : Params) (thread : ThreadCoord (geometry p)) :
    DescriptorRegisters p (prefillEntry p thread (fixedEntry p thread)):=by
  intro role
  have source:=fixed_entry_descriptor_registers p thread role
  have input : 20+role.val=4 ∨ 20+role.val=20 ∨ 20+role.val=21 ∨ 20+role.val=22:=by
    fin_cases role <;> simp
  have header:=(first_barrier_preserves_input p thread (fixedEntry p thread) (20+role.val) input).trans source
  cases flag : producerFlag p thread <;>
    simpa only [prefillEntry,afterFirstBarrier,flag,Bool.false_eq_true,reduceIte,
      MachineState.advance,MachineState.emitKinds] using header

theorem PrefillData.descriptor_registers {p : Params} {initial : InitialMemory}
    {thread : ThreadCoord (geometry p)} {oracle : Oracle} {entry final : MachineState}
    (data : PrefillData p initial thread oracle entry final) (known : DescriptorRegisters p entry) :
    DescriptorRegisters p final:=by
  rcases data with ⟨_,a0,b0,a1,dataA0,dataB0,dataA1,dataB1⟩|⟨_,rfl⟩
  · apply DescriptorRegisters.of_registers known
    exact dataB1.registers.trans (dataA1.registers.trans
      (dataB0.registers.trans dataA0.registers))
  · exact known

theorem initial_tma_descriptor_pointer (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (known : DescriptorRegisters p state) (stage role : Fin 2) :
    state.memoryPointer (geometry p) thread (initialTmaSpec stage role).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)):=by
  simp [initialTmaSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
    known role,pure,Except.pure,bind,Except.bind]

theorem refill_tma_descriptor_pointer (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (known : DescriptorRegisters p state) (role : Fin 2) :
    state.memoryPointer (geometry p) thread (refillTmaSpec role).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)):=by
  simp [refillTmaSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
    known role,pure,Except.pure,bind,Except.bind]

/-- The actual completed prefill retains the descriptor pointers produced by
cvta.param, for arbitrary ordinary-data Oracle and original Pre. -/
theorem complete_prefill_descriptor_registers (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (steps : Nat) (complete : (runState p profile initial thread oracle steps).status=.exited) :
    DescriptorRegisters p (runState p profile initial thread oracle (prefillSteps p thread)):=by
  obtain ⟨final,reached,_,_,data⟩:=complete_prefill p profile initial a b pre thread oracle steps complete
  rw [reached]
  apply data.descriptor_registers
  have entry:=actual_fixed_entry p profile initial a b pre thread oracle
  change runState p profile initial thread oracle 4=fixedEntry p thread at entry
  rw [entry]
  exact prefill_entry_descriptor_registers p thread

#print axioms fixed_entry_descriptor_registers
#print axioms prefill_entry_descriptor_registers
#print axioms PrefillData.descriptor_registers
#print axioms initial_tma_descriptor_pointer
#print axioms refill_tma_descriptor_pointer
#print axioms complete_prefill_descriptor_registers
end HopperMatmulParam
