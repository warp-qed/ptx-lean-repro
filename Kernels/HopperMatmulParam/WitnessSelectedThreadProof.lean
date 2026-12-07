import Kernels.HopperMatmulParam.WitnessSelectedSourceProof
import Kernels.HopperMatmulParam.WitnessOutputProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Retained operational proof metadata for the SAME chosen thread run. -/
structure SelectedThreadLoop
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (answers : LoopAnswers) (tail : Oracle)
    (steps : Nat) where
  entry : MachineState
  count : Nat
  final : MachineState
  entryRun : runState p profile initial thread (sourceOracle p initial thread answers tail)
    (prefillSteps p thread+6)=entry
  loopRun : runState p profile initial thread (sourceOracle p initial thread answers tail)
    (prefillSteps p thread+6+count)=final
  trace : SelectedLoopTrace p initial profile thread (sourceOracle p initial thread answers tail)
    answers p.slices (producerFlag p thread) (prefillSteps p thread+6) 0 entry count final
  stepsEq : steps=prefillSteps p thread+6+count+14
  outputPC : final.pc=54
  outputRunning : final.status=.running
  threadIndex : final.registers 5=some (.bits 32 (threadWord p thread))
  outputPointer : final.registers 22=some (.bits 64 p.c)
  outputValues : ∀ element : Fin 4,final.registers (30+element.val)=
    some (.real .f32 (answers.result (p.slices.toNat-1) element))

theorem selected_thread_execution_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (answers : LoopAnswers)
    (two : ∀ slice role element,(answers.payload slice role element).size=2) (tail : Oracle) :
    ∃ steps,(runState p profile initial thread (sourceOracle p initial thread answers tail) steps).status=.exited ∧
      Nonempty (SelectedThreadLoop p profile initial thread answers tail steps) := by
  let O:=sourceOracle p initial thread answers tail
  obtain ⟨entry,count,loopFinal,entryRun,loopRun,trace,pc,running,threadIndex,base,registers,tailAnswers⟩:=
    selected_source_to_output p profile initial a b pre thread answers two tail
  obtain ⟨output,exitedRun,exited,query⟩:=original_output_exists p profile initial a b pre thread O loopFinal
    (prefillSteps p thread+6+count) (answers.result (p.slices.toNat-1)) loopRun pc running threadIndex base registers
  refine ⟨prefillSteps p thread+6+count+14,?_,⟨⟨entry,count,loopFinal,entryRun,loopRun,trace,rfl,pc,running,threadIndex,base,registers⟩⟩⟩
  rw [exitedRun]
  exact exited

#print axioms selected_thread_execution_exists
end HopperMatmulParam.Witness
