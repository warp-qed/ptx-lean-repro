import Common.Proof.Execution.Collectives.WgmmaDataRules
import Kernels.HopperMatmulParam.DescriptorProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Exact decoded issue at the application's actual PC 39. -/
def multiplySpec : WgmmaInstruction :=
  { n:=⟨0,by decide⟩,format:=.f16,destination:=fun i=>[30,31,32,33][i.val]'(by exact i.isLt),
    a:=.shared 23 false,b:=24,transposeB:=false,
    scaleD:=.immediate (.predicate true),negateA:=false,negateB:=false }

theorem multiply_destination (element : Fin 4) :
    multiplySpec.destination element=30+element.val := by
  fin_cases element <;> rfl

theorem multiply_source : program[39]?=some ⟨none,.wgmma multiplySpec⟩ := rfl

/-- Stage arithmetic, arbitrarily many finite failed polls, and descriptor
construction are the actual run, without a fixed Oracle or fixed poll count. -/
theorem complete_to_multiply (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (counter : BitVec 32) (s : MachineState)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=24) (running : s.status=.running)
    (hc : s.registers 6=some (.bits 32 counter)) :
    ∃ polls waited final,
      runState p profile initial thread O (index+8+polls)=waited ∧
      WaitTrace p thread O counter (stagePrefix counter s 8) polls waited ∧
      runState p profile initial thread O (index+8+polls+5)=final ∧
      final.pc=39 ∧ final.status=.running ∧
      final.registers 23=some (.bits 64 (tileDescriptor (aBufferStart (stageIndex counter))).raw) ∧
      final.registers 24=some (.bits 64 (tileDescriptor (bBufferStart (stageIndex counter))).raw) ∧
      final.registers 6=s.registers 6 ∧
      (∀ element : Fin 4,final.registers (30+element.val)=s.registers (30+element.val)) := by
  have controlRun:=run_stage_control p initial profile thread O counter s index pc running hc reached 8 (by decide)
  have controlFrame:=stage_frame counter s 8 (by decide)
  obtain ⟨polls,waited,waitRun,trace,waitPC,waitRunning⟩:=
    complete_wait_loop p initial profile thread O steps (index+8) complete counter (stagePrefix counter s 8)
      (stage_wait_inputs counter s) controlRun (by rw [controlFrame.1,pc]) (controlFrame.2.1.trans running)
  have waitedStage : waited.registers 8=some (.bits 32 (stageWord counter)) :=
    (trace.register_frame 8 (by decide)).trans (stage_registers counter s).1
  let final:=descriptorPrefix counter waited 5
  have finalRun:=run_descriptor_control p initial profile thread O counter waited (index+8+polls)
    waitPC waitRunning waitedStage waitRun 5 (by decide)
  have finalFrame:=descriptor_frame counter waited 5 (by decide)
  have values:=descriptor_registers counter waited
  refine ⟨polls,waited,final,waitRun,trace,finalRun,?_,finalFrame.2.1.trans waitRunning,?_,?_,?_,?_⟩
  · rw [finalFrame.1,waitPC]
  · rw [values.1,(actual_descriptor_words counter).1]
  · rw [values.2,(actual_descriptor_words counter).2]
  · exact (descriptor_register_frame counter waited 6 (by decide) (by decide) (by decide)).trans
      ((trace.register_frame 6 (by decide)).trans (stage_preserves_counter counter s))
  · intro element
    have ne23 : 30+element.val≠23 := by omega
    have ne24 : 30+element.val≠24 := by omega
    have ne25 : 30+element.val≠25 := by omega
    exact (descriptor_register_frame counter waited (30+element.val) ne23 ne24 ne25).trans
      ((WaitTrace.register_frame trace (30+element.val) (show (30+element.val:Nat)≠1 by omega)).trans
        (stage_preserves_accumulators counter s element))

/-- Successful issue yields the public evaluator's full operand/result/event
provenance. This does not assume the guarded matrix-product result. -/
theorem complete_multiply_issue (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (s : MachineState) (reached : runState p profile initial thread O index=s)
    (pc : s.pc=39) (running : s.status=.running) :
    ∃ (next : MachineState) (data : MachineState.WgmmaData multiplySpec),
      runState p profile initial thread O (index+1)=next ∧
      s.evalWgmma (geometry p) thread (memory p initial) O multiplySpec=.ok next ∧
      data.Valid s next (geometry p) thread (memory p initial) O := by
  have hr : (runState p profile initial thread O index).status=.running := by rw [reached];exact running
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p initial)
    O steps index complete hr
  obtain ⟨next,evaluation,runNext⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p initial) O steps index (.wgmma multiplySpec)
    complete before hr (by
      change program[(runState p profile initial thread O index).pc]?=_
      rw [reached,pc];exact multiply_source)
  change (runState p profile initial thread O index).evalWgmma (geometry p) thread (memory p initial) O
    multiplySpec=.ok next at evaluation
  rw [reached] at evaluation
  obtain ⟨data,valid⟩:=MachineState.evalWgmma_data_provenance s next (geometry p) thread
    (memory p initial) O multiplySpec evaluation
  exact ⟨next,data,runNext,evaluation,valid⟩

#print axioms multiply_destination
#print axioms multiply_source
#print axioms complete_to_multiply
#print axioms complete_multiply_issue
end HopperMatmulParam
