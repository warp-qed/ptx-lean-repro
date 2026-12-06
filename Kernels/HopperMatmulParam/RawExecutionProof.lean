import Kernels.HopperMatmulParam.OutputExitProof
import Kernels.HopperMatmulParam.EntrySnapshotProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Source-level normalization evidence for an already Complete execution.
It retains actual parameters, prefill transfers, every iteration/Oracle poll,
each WGMMA issue/refill, exact output accesses and the final ret state.
It neither asserts Consistent nor supplies an execution-existence witness. -/
structure RawExecutionSnapshot (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) where
  entry : EntrySnapshot p initial profile thread O
  loopCount : Nat
  loopFinal : MachineState
  loopRun : runState p profile initial thread O (prefillSteps p thread+6+loopCount)=loopFinal
  loopTrace : LoopTrace p initial profile thread O entry.tripCount (producerFlag p thread)
    (prefillSteps p thread+6) 0 entry.ready loopCount loopFinal
  loopPC : loopFinal.pc=54
  loopRunning : loopFinal.status=.running
  values : Fin 4 → ℝ
  loopValues : ∀ element,loopFinal.registers (30+element.val)=some (.real .f32 (values element))
  output : OutputSnapshot p initial thread (threadWord p thread) entry.output values loopFinal
  outputAddressRun : runState p profile initial thread O (prefillSteps p thread+6+loopCount+9)=
    outputPrefix (threadWord p thread) entry.output loopFinal 9
  outputWrittenRun : runState p profile initial thread O (prefillSteps p thread+6+loopCount+13)=output.written
  outputExitRun : runState p profile initial thread O (prefillSteps p thread+6+loopCount+14)=output.final
  completedRun : runState p profile initial thread O steps=output.final

theorem complete_raw_execution (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ∃ snapshot : RawExecutionSnapshot p initial profile thread O steps,True := by
  obtain ⟨entry,_⟩:=complete_entry p initial profile a b pre thread O steps complete
  obtain ⟨count,final,loopRun,trace,pc,running,stable⟩:=
    complete_loop p initial profile thread O steps (prefillSteps p thread+6) complete 0 entry.tripCount
      (producerFlag p thread) entry.ready entry.readyInputs entry.readyRun entry.readyPC entry.readyRunning
  obtain ⟨values,registers⟩:=trace.final_accumulators
  have tid : final.registers 5=some (.bits 32 (threadWord p thread)) :=
    (stable 2).trans entry.readyThread
  have base : final.registers 22=some (.bits 64 entry.output) :=
    (stable 5).trans entry.readyOutput
  obtain ⟨output,addressRun,writtenRun,exitRun,completedRun⟩:=
    complete_output p initial profile thread O steps (prefillSteps p thread+6+count) complete
      final (threadWord p thread) entry.output values loopRun pc running tid base registers
  exact ⟨⟨entry,count,final,loopRun,trace,pc,running,values,registers,output,
    addressRun,writtenRun,exitRun,completedRun⟩,trivial⟩

#print axioms complete_raw_execution
end HopperMatmulParam
