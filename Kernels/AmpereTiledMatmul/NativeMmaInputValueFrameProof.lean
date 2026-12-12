import Kernels.AmpereTiledMatmul.NativeActualSliceMatrixValuesFrameProof
import Kernels.AmpereTiledMatmul.MmaInputValueProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The actual MMA operand record reads the actual two loaded register
fragments at the same source prefix, whose matrix values were proved above. -/
theorem consistent_actual_slice_mma_record_operands (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16)
    (input output : MachineState) (d : MachineState.MmaData)
    (runInput : runNative p profile thread larger (e.execution.oracle thread) (84+15*slice)=input)
    (valid : d.valid input output (geometry p) thread (e.execution.oracle thread) mmaInstruction) :
    MmaInputFragments p initial a b pre thread active slice before (d.record input mmaInstruction) := by
  obtain ⟨published,loadA,loadB,dA,dB,_,runA,runB,validA,validB,valuesA,valuesB⟩:=
    consistent_actual_slice_matrix_values p profile initial a b pre larger extension e complete w constraints thread active slice before
  have inputEq : input=loadB:=runInput.symm.trans runB
  rw [inputEq] at valid ⊢
  have regsA : ∀ i : Fin 4,loadB.registers (loadAInstruction.destination i)=some (.packedReal .f16 2 (dA.values i)):=by
    intro i
    rw [validB.nextState,load_b_keeps_a_registers,validA.nextState]
    exact MachineState.LdMatrixData.result_register dA published (geometry p) thread validA.destinations i
  have regsB : ∀ i : Fin 2,loadB.registers (loadBInstruction.destination i)=some (.packedReal .f16 2 (dB.values i)):=by
    intro i
    rw [validB.nextState]
    exact MachineState.LdMatrixData.result_register dB loadA (geometry p) thread validB.destinations i
  have operands:=mma_reads_actual_loaded_operands p thread (e.execution.oracle thread) loadB output dA dB d valid regsA regsB
  constructor
  · intro element
    have expected:=valuesA ⟨element.val/2,by omega⟩ ⟨element.val%2,by omega⟩
    have elementEq : (⟨2*(element.val/2)+element.val%2,by omega⟩ : Fin 8)=element:=by
      apply Fin.ext
      change 2*(element.val/2)+element.val%2=element.val
      omega
    change d.a ⟨element.val/2,by omega⟩ ⟨element.val%2,by omega⟩=_
    rw [operands.1]
    simpa only [elementEq] using expected
  · intro element
    have expected:=valuesB ⟨element.val/2,by omega⟩ ⟨element.val%2,by omega⟩
    have elementEq : (⟨2*(element.val/2)+element.val%2,by omega⟩ : Fin 4)=element:=by
      apply Fin.ext
      change 2*(element.val/2)+element.val%2=element.val
      omega
    change d.b ⟨element.val/2,by omega⟩ ⟨element.val%2,by omega⟩=_
    rw [operands.2]
    simpa only [elementEq] using expected

#print axioms consistent_actual_slice_mma_record_operands
end AmpereTiledMatmul.NativeFrame
