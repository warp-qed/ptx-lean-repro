import Kernels.HopperMatmulParam.LoopTraceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem PrefillData.registers {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p initial thread O entry final) :
    final.registers=entry.registers := by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · exact db1.registers.trans (da1.registers.trans (db0.registers.trans da0.registers))
  · rw [equal]

theorem prefill_entry_input (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (register : Register)
    (input : register=4 ∨ register=20 ∨ register=21 ∨ register=22) :
    (prefillEntry p thread s).registers register=s.registers register:=by
  cases flag : producerFlag p thread <;>
    simpa only [prefillEntry,flag,Bool.false_eq_true,reduceIte,afterFirstBarrier,
      MachineState.advance,MachineState.emitKinds] using first_barrier_preserves_input p thread s register input

theorem prefill_entry_thread (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (prefillEntry p thread s).registers 5=some (.bits 32 (threadWord p thread)) := by
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
      afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.write,MachineState.advance,PTX.put]

theorem prefill_entry_producer (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (prefillEntry p thread s).registers 0=some (.predicate (producerFlag p thread)) := by
  cases flag : producerFlag p thread <;>
    simpa only [prefillEntry,flag,Bool.false_eq_true,reduceIte,afterFirstBarrier,
      MachineState.advance,MachineState.emitKinds] using first_barrier_predicate p thread s

theorem loop_ready_control_registers (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (loopReady p thread s).registers 0=s.registers 0 ∧
    (loopReady p thread s).registers 5=s.registers 5 := by
  simp [loopReady,loopInitPrefix,loopInitDst,loopInitValue,MachineState.emitKinds,
    MachineState.advance,MachineState.write,PTX.put]

#print axioms PrefillData.registers
#print axioms prefill_entry_input
#print axioms prefill_entry_thread
#print axioms prefill_entry_producer
#print axioms loop_ready_control_registers
end HopperMatmulParam
