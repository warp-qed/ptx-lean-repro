import Kernels.HopperMatmulParam.LoopInitializationProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def loopReady (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) : MachineState :=
  ((loopInitPrefix s 5).emitKinds (geometry p) thread
    [.wgmmaControl ⟨(loopInitPrefix s 5).pc,.fence⟩]).advance

theorem loop_fence_source : program[23]?=some ⟨none,.wgmmaFence⟩ := rfl
theorem actual_loop_fence (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    (loopInitPrefix s 5).evalOpcode (geometry p) thread profile (memory p initial) O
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

theorem loop_ready_preserves_input (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (register : Register)
    (input : register=4 ∨ register=20 ∨ register=21 ∨ register=22) :
    (loopReady p thread s).registers register=s.registers register:=by
  rcases input with rfl|rfl|rfl|rfl <;>
    simp [loopReady,loopInitPrefix,loopInitDst,loopInitValue,
      MachineState.emitKinds,MachineState.advance,MachineState.write,PTX.put]

theorem run_to_loop_ready (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) (index : Nat)
    (pc : s.pc=18) (running : s.status=.running)
    (reached : runState p profile initial thread O index=s) :
    runState p profile initial thread O (index+6)=loopReady p thread s := by
  have initRun:=run_loop_initialization p profile initial thread O s index pc running reached 5 (by decide)
  have frame:=loop_init_frame s 5 (by decide)
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+5)
    (loopInitPrefix s 5) (loopReady p thread s) .wgmmaFence initRun
    (frame.2.1.trans running) (by rw [frame.1,pc];exact loop_fence_source)
    (actual_loop_fence p initial profile thread O s)

theorem complete_loop_ready (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ∃ prefill final,
      runState p profile initial thread O (prefillSteps p thread)=prefill ∧
      PrefillData p initial thread O
        (prefillEntry p thread (runState p profile initial thread O 4)) prefill ∧
      runState p profile initial thread O (prefillSteps p thread+6)=final ∧
      final=loopReady p thread prefill ∧
      final.pc=24 ∧ final.status=.running ∧
      final.registers 6=some (.bits 32 0) ∧
      ∀ element : Fin 4,final.registers (30+element.val)=some (.real .f32 0) := by
  obtain ⟨prefill,reached,pc,running,data⟩:=complete_prefill p profile initial a b pre thread O steps complete
  have runFinal:=run_to_loop_ready p initial profile thread O prefill (prefillSteps p thread) pc running reached
  have frame:=loop_ready_frame p thread prefill
  have regs:=loop_ready_registers p thread prefill
  exact ⟨prefill,loopReady p thread prefill,reached,data,runFinal,rfl,
    by rw [frame.1,pc],frame.2.1.trans running,regs.1,regs.2⟩

#print axioms loop_fence_source
#print axioms actual_loop_fence
#print axioms loop_ready_frame
#print axioms loop_ready_registers
#print axioms loop_ready_preserves_input
#print axioms run_to_loop_ready
#print axioms complete_loop_ready
end HopperMatmulParam
