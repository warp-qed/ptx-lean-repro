import Kernels.HopperMatmulParam.WitnessMatrixEntryReadsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
theorem matrix_source_to_output_with_transfer_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tail : Oracle) :
    let O:=sourceOracle p initial thread (matrixAnswers p initial a b thread) tail
    ∃ entry count final,
      runState p profile initial thread O (prefillSteps p thread+6)=entry ∧
      runState p profile initial thread O (prefillSteps p thread+6+count)=final ∧
      CopyAnnotatedLoopTrace p initial profile thread O (matrixAnswers p initial a b thread) p.slices (producerFlag p thread) (prefillSteps p thread+6) 0 entry count final ∧
      final.pc=54 ∧ final.status=.running ∧
      final.registers 5=some (.bits 32 (threadWord p thread)) ∧ final.registers 22=some (.bits 64 p.c) ∧
      (∀ element : Fin 4,final.registers (30+element.val)=
        some (.real .f32 ((matrixAnswers p initial a b thread).result (p.slices.toNat-1) element))) ∧
      (∀ offset,O (final.query+offset)=tail offset):=by
  let answers := matrixAnswers p initial a b thread
  dsimp only
  let suffix:=loopOracle p (producerFlag p thread) answers tail p.slices.toNat 0
  let O:=sourceOracle p initial thread answers tail
  obtain ⟨entry,reached,entryPC,entryRunning,inputs,maps,threadIndex,base,accumulators,query,atQuery⟩:=
    original_loop_initialization_exists p profile initial a b pre thread suffix
  have positive : 0<p.slices.toNat:=by have bound:=pre.atLeastTwoSlices;omega
  obtain ⟨count,final,executed,trace,finalPC,finalRunning,stable,finalQuery,finalAnswers,finalRegisters⟩:=
    matrix_loop_with_transfer_facts_exists p profile initial a b pre thread O (producerFlag p thread) tail
      p.slices.toNat 0 entry (prefillSteps p thread+6) (fun _=>0) positive (by simp)
      inputs maps accumulators reached entryPC entryRunning atQuery
  exact ⟨entry,count,final,reached,executed,trace,finalPC,finalRunning,
    (stable 2).trans threadIndex,(stable 5).trans base,finalRegisters,finalAnswers⟩

#print axioms matrix_source_to_output_with_transfer_facts
end HopperMatmulParam.Witness
