import Kernels.HopperMatmulParam.OutputLayoutProof
import Common.Proof.Execution.Memory.RealMemoryRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def outputStoreAddress (element : Fin 4) : MemoryOperand :=
  ⟨.register 26,Int.ofNat (outputDelta element)⟩
def outputStoreSpec (element : Fin 4) : ScalarStore :=
  RealMemory.store (.register (30+element.val)) (outputStoreAddress element)

theorem output_store_source (element : Fin 4) :
    program[63+element.val]?=some ⟨none,.store (outputStoreSpec element)⟩ := by
  fin_cases element <;> rfl

theorem complete_output_store (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (element : Fin 4) (s : MachineState) (pointer : BitVec 64) (value : ℝ)
    (reached : runState p profile initial thread O index=s)
    (pc : s.pc=63+element.val) (running : s.status=.running)
    (hp : s.registers 26=some (.bits 64 pointer))
    (hv : s.registers (30+element.val)=some (.real .f32 value)) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (pointer+BitVec.ofNat 64 (outputDelta element)) ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access ∧
      runState p profile initial thread O (index+1)=RealMemory.writeResult (geometry p) thread s access := by
  apply RealMemory.complete_store program (geometry p) thread profile (memory p initial) O steps index s
    (.register (30+element.val)) (outputStoreAddress element)
    (pointer+BitVec.ofNat 64 (outputDelta element)) value complete reached running
  · rw [pc];exact output_store_source element
  · simp [outputStoreAddress,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,hp,
      pure,Except.pure,bind,Except.bind]
    all_goals fin_cases element <;> rfl
  · simp [MachineState.operand,hv]

/-- The four actual stores, carrying their exact byte accesses and values.
The trace is evidence, not an added execution/consistency condition. -/
inductive StoreTrace (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (pointer : BitVec 64) (values : Fin 4 → ℝ) (entry : MachineState) :
    Nat → MachineState → Prop where
  | empty : StoreTrace p initial thread pointer values entry 0 entry
  | write {count state} (tail : StoreTrace p initial thread pointer values entry count state)
      (bound : count<4) (access : MemoryAccess SymbolicByte)
      (valid : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (pointer+BitVec.ofNat 64 (outputDelta ⟨count,bound⟩))
        ⟨4,by decide,realBytes .f32 (values ⟨count,bound⟩)⟩ 4=.ok access) :
      StoreTrace p initial thread pointer values entry (count+1)
        (RealMemory.writeResult (geometry p) thread state access)

theorem StoreTrace.frame {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    final.pc=entry.pc+count ∧ final.status=entry.status ∧
    final.query=entry.query ∧ final.instruction=entry.instruction+count ∧ final.registers=entry.registers := by
  induction trace with
  | empty=>exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | @write count state tail bound access valid ih=>
    obtain ⟨pc,status,query,instruction,registers⟩:=ih
    exact ⟨by change state.pc+1=entry.pc+(count+1);omega,status,query,
      by change state.instruction+1=entry.instruction+(count+1);omega,registers⟩

theorem complete_output_writes (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (s : MachineState) (pointer : BitVec 64) (values : Fin 4 → ℝ)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=63) (running : s.status=.running)
    (hp : s.registers 26=some (.bits 64 pointer))
    (hv : ∀ element,s.registers (30+element.val)=some (.real .f32 (values element))) :
    ∀ count,count≤4 → ∃ final,runState p profile initial thread O (index+count)=final ∧
      StoreTrace p initial thread pointer values s count final := by
  intro count bound
  induction count with
  | zero=>exact ⟨s,by simpa using reached,.empty⟩
  | succ count ih=>
    obtain ⟨state,reachedState,trace⟩:=ih (by omega)
    let element : Fin 4:=⟨count,by omega⟩
    have frame:=trace.frame
    obtain ⟨access,valid,runNext⟩:=complete_output_store p initial profile thread O steps (index+count)
      complete element state pointer (values element) reachedState
      (by rw [frame.1,pc]) (frame.2.1.trans running)
      (by rw [frame.2.2.2.2];exact hp) (by rw [frame.2.2.2.2];exact hv element)
    refine ⟨RealMemory.writeResult (geometry p) thread state access,?_,.write trace element.isLt access valid⟩
    simpa only [Nat.add_assoc] using runNext

#print axioms output_store_source
#print axioms complete_output_store
#print axioms StoreTrace.frame
#print axioms complete_output_writes
end HopperMatmulParam
