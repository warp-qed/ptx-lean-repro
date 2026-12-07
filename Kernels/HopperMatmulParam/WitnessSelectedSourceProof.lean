import Kernels.HopperMatmulParam.WitnessSourceLoopProof
import Kernels.HopperMatmulParam.WitnessSelectedLoopProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- For every original Pre,the actual initialized source loop reaches the
output segment with its real thread index,C pointer and final result vector.
The actual LoopTrace is built,not extracted from an assumed Complete run. -/
theorem selected_source_to_output
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (answers : LoopAnswers)
    (two : ∀ slice role element,(answers.payload slice role element).size=2) (tail : Oracle) :
    let O:=sourceOracle p initial thread answers tail
    ∃ entry count final,
      runState p profile initial thread O (prefillSteps p thread+6)=entry ∧
      runState p profile initial thread O (prefillSteps p thread+6+count)=final ∧
      SelectedLoopTrace p initial profile thread O answers p.slices (producerFlag p thread) (prefillSteps p thread+6) 0 entry count final ∧
      final.pc=54 ∧ final.status=.running ∧
      final.registers 5=some (.bits 32 (threadWord p thread)) ∧ final.registers 22=some (.bits 64 p.c) ∧
      (∀ element : Fin 4,final.registers (30+element.val)=
        some (.real .f32 (answers.result (p.slices.toNat-1) element))) ∧
      (∀ offset,O (final.query+offset)=tail offset):=by
  dsimp only
  let suffix:=loopOracle p (producerFlag p thread) answers tail p.slices.toNat 0
  let O:=sourceOracle p initial thread answers tail
  obtain ⟨entry,reached,entryPC,entryRunning,inputs,maps,threadIndex,base,accumulators,query,atQuery⟩:=
    original_loop_initialization_exists p profile initial a b pre thread suffix
  have positive : 0<p.slices.toNat:=by have bound:=pre.atLeastTwoSlices;omega
  obtain ⟨count,final,executed,trace,finalPC,finalRunning,stable,finalQuery,finalAnswers,finalRegisters⟩:=
    selected_loop_exists p profile initial a b pre thread O (producerFlag p thread) answers two tail
      p.slices.toNat 0 entry (prefillSteps p thread+6) (fun _=>0) positive (by simp)
      inputs maps accumulators reached entryPC entryRunning atQuery
  exact ⟨entry,count,final,reached,executed,trace,finalPC,finalRunning,
    (stable 2).trans threadIndex,(stable 5).trans base,finalRegisters,finalAnswers⟩

#print axioms selected_source_to_output
end HopperMatmulParam.Witness
