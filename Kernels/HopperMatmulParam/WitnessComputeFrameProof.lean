import Kernels.HopperMatmulParam.WitnessComputeRunProof
import Kernels.HopperMatmulParam.IterationFramesProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The held-register frame follows directly from actual evaluator data,
for both extracted and constructively built snapshots. No Complete premise. -/
theorem snapshot_held_registers {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) :
    ∀ slot,snapshot.final.registers (heldRegister slot)=
      (stagePrefix counter entry 8).registers (heldRegister slot):=by
  intro slot
  have lt : heldRegister slot<30:=by fin_cases slot <;> decide
  have n1 : heldRegister slot≠1:=by fin_cases slot <;> decide
  have n23 : heldRegister slot≠23:=by fin_cases slot <;> decide
  have n24 : heldRegister slot≠24:=by fin_cases slot <;> decide
  have n25 : heldRegister slot≠25:=by fin_cases slot <;> decide
  have matrixFrame : snapshot.issued.registers (heldRegister slot)=
      (descriptorPrefix counter snapshot.waited 5).registers (heldRegister slot):=by
    rw [snapshot.valid.nextState]
    exact (multiply_data_frame p thread _ snapshot.data).2.2 ⟨heldRegister slot,lt⟩
  change snapshot.issued.registers (heldRegister slot)=_
  exact matrixFrame.trans
    ((descriptor_register_frame counter snapshot.waited (heldRegister slot) n23 n24 n25).trans
      (snapshot.trace.register_frame (heldRegister slot) n1))

/-- The actual WGMMA destination writes survive commit,wait-group and CTA
barrier. Their numerical legality is separately required by the protocol. -/
theorem snapshot_result_registers {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (element : Fin 4) :
    snapshot.final.registers (30+element.val)=some (.real .f32 (snapshot.data.result element)):=by
  change snapshot.issued.registers (30+element.val)=_
  rw [snapshot.valid.nextState]
  simpa only [multiply_destination] using snapshot.data.result_register
    (descriptorPrefix counter snapshot.waited 5) (geometry p) thread snapshot.valid.distinct element

/-- Source loop inputs and refill barrier survive a constructed compute,
using the same frame as arbitrary complete executions. -/
theorem snapshot_loop_inputs {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry)
    (inputs : LoopInputs counter tripCount producer entry) :
    LoopInputs counter tripCount producer snapshot.final ∧
      snapshot.final.registers 13=some (.bits 32 (barrierWord counter)) ∧
      ∀ slot,snapshot.final.registers (stableRegister slot)=entry.registers (stableRegister slot):=
  compute_loop_inputs snapshot inputs (snapshot_held_registers snapshot)

#print axioms snapshot_held_registers
#print axioms snapshot_result_registers
#print axioms snapshot_loop_inputs
end HopperMatmulParam.Witness
