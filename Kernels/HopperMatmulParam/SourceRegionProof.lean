import Kernels.HopperMatmulParam.ComputeWaitRegisterUseProof
import Common.Proof.Execution.Trace.RunPCBoundRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536

noncomputable def sourceNextPC (pc : Nat) : Nat :=
  match program[pc]? with
  | some instruction=>MachineState.opcodeNextPC instruction.opcode pc
  | none=>pc

theorem source_closed_cuts :
    ∀ (cut : Fin 2) (pc : Fin 68),
      (if cut.val=0 then 24 else 54)≤ pc.val →
      (if cut.val=0 then 24 else 54)≤ sourceNextPC pc.val := by decide

theorem source_cut_closed (cut : Fin 2) (pc : Nat) (instruction : Instruction)
    (fetch : program[pc]?=some instruction)
    (lower : (if cut.val=0 then 24 else 54)≤ pc) :
    (if cut.val=0 then 24 else 54)≤ MachineState.opcodeNextPC instruction.opcode pc := by
  have bound : pc<68 := by
    have b:pc<program.length := (List.getElem?_eq_some_iff.mp fetch).1
    exact b
  have closed:=source_closed_cuts cut ⟨pc,bound⟩ lower
  simpa only [sourceNextPC,fetch] using closed

/-- Every state between the initialized loop head and an actual issue is
inside the source's loop region. The output suffix cannot return to a loop. -/
theorem issue_prefix_pc_region (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ExecutionCandidate (kernel p profile initial)) (admitted : KernelAdmitted (kernel p profile initial))
    (thread : ThreadCoord (geometry p)) (entry : EntrySnapshot p initial profile thread (e.oracle thread))
    (inputIndex index : Nat)
    (inputPC : (runState p profile initial thread (e.oracle thread) inputIndex).pc=39)
    (lower : prefillSteps p thread+6≤ index) (upper : index≤ inputIndex) :
    24≤ (runState p profile initial thread (e.oracle thread) index).pc ∧
      (runState p profile initial thread (e.oracle thread) index).pc≤ 53 := by
  have readyPC : (runState p profile initial thread (e.oracle thread) (prefillSteps p thread+6)).pc=24 := by
    rw [entry.readyRun];exact entry.readyPC
  have inLoop:=MachineState.run_pc_lower_bound program (geometry p) thread profile (memory p initial)
    (e.oracle thread) 24 (prefillSteps p thread+6) index admitted.instructions
    (source_cut_closed 0) lower (by
      change 24≤(runState p profile initial thread (e.oracle thread) (prefillSteps p thread+6)).pc
      rw [readyPC])
  change 24≤ (runState p profile initial thread (e.oracle thread) index).pc at inLoop
  refine ⟨inLoop,?_⟩
  by_contra after
  have suffix:=MachineState.run_pc_lower_bound program (geometry p) thread profile (memory p initial)
    (e.oracle thread) 54 index inputIndex admitted.instructions (source_cut_closed 1) upper (by
      change 54≤ (runState p profile initial thread (e.oracle thread) index).pc
      omega)
  change 54≤ (runState p profile initial thread (e.oracle thread) inputIndex).pc at suffix
  rw [inputPC] at suffix
  omega

#print axioms source_closed_cuts
#print axioms source_cut_closed
#print axioms issue_prefix_pc_region
end HopperMatmulParam
