import Kernels.HopperMatmul.LoopInitializationProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def loopReady (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) : MachineState :=
  ((loopInitPrefix s 5).emitKinds (geometry p) thread
    [.wgmmaControl ⟨(loopInitPrefix s 5).pc,.fence⟩]).advance

theorem loop_fence_source : program[23]?=some ⟨none,.wgmmaFence⟩ := rfl
theorem actual_loop_fence (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    (loopInitPrefix s 5).evalOpcode (geometry p) thread profile (memory p) O
      .wgmmaFence=.ok (loopReady p thread s) := rfl

theorem loop_ready_frame (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) :
    (loopReady p thread s).pc=s.pc+6 ∧
    (loopReady p thread s).status=s.status ∧
    (loopReady p thread s).query=s.query ∧
    (loopReady p thread s).instruction=s.instruction+6 := by
  have frame:=loop_init_frame s 5 (by decide)
  exact ⟨by change (loopInitPrefix s 5).pc+1=s.pc+6;rw [frame.1],
    frame.2.1,frame.2.2.1,
    by change (loopInitPrefix s 5).instruction+1=s.instruction+6;rw [frame.2.2.2.1]⟩

theorem loop_ready_registers (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) :
    (loopReady p thread s).registers 6=some (.bits 32 0) ∧
    ∀ element : Fin 4,(loopReady p thread s).registers (30+element.val)=some (.real .f32 0) :=
  initial_loop_registers s

theorem loop_ready_preserves_parameters (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) :
    (loopReady p thread s).registers (slotDst slot)=s.registers (slotDst slot) := by
  fin_cases slot <;>
    simp [loopReady,loopInitPrefix,loopInitDst,loopInitValue,slotDst,
      MachineState.emitKinds,MachineState.advance,MachineState.write,PTX.put]

theorem run_to_loop_ready (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (index : Nat)
    (pc : s.pc=18) (running : s.status=.running)
    (reached : runState p profile thread O index=s) :
    runState p profile thread O (index+6)=loopReady p thread s := by
  have initRun:=run_loop_initialization p profile thread O s index pc running reached 5 (by decide)
  have frame:=loop_init_frame s 5 (by decide)
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O (index+5)
    (loopInitPrefix s 5) (loopReady p thread s) .wgmmaFence initRun
    (frame.2.1.trans running) (by rw [frame.1,pc];exact loop_fence_source)
    (actual_loop_fence p profile thread O s)

theorem complete_loop_ready (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∃ prefill final,
      runState p profile thread O (prefillSteps p thread)=prefill ∧
      PrefillData p thread O
        (prefillEntry p thread (runState p profile thread O 4)) prefill ∧
      runState p profile thread O (prefillSteps p thread+6)=final ∧
      final=loopReady p thread prefill ∧
      final.pc=24 ∧ final.status=.running ∧
      final.registers 6=some (.bits 32 0) ∧
      ∀ element : Fin 4,final.registers (30+element.val)=some (.real .f32 0) := by
  obtain ⟨prefill,reached,pc,running,data⟩:=complete_prefill p profile thread O steps complete
  have runFinal:=run_to_loop_ready p profile thread O prefill (prefillSteps p thread) pc running reached
  have frame:=loop_ready_frame p thread prefill
  have regs:=loop_ready_registers p thread prefill
  exact ⟨prefill,loopReady p thread prefill,reached,data,runFinal,rfl,
    by rw [frame.1,pc],frame.2.1.trans running,regs.1,regs.2⟩

#print axioms loop_fence_source
#print axioms actual_loop_fence
#print axioms loop_ready_frame
#print axioms loop_ready_registers
#print axioms loop_ready_preserves_parameters
#print axioms run_to_loop_ready
#print axioms complete_loop_ready
end HopperMatmul
