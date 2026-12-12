import Kernels.AmpereTiledMatmul.ComponentRealValueProof
import Kernels.AmpereTiledMatmul.NativeActualSliceInputBytesFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Both actual matrix loads in every source slice contain the original
matrix elements at their ISA fragment coordinates. No value oracle is chosen. -/
theorem consistent_actual_slice_matrix_values (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ (published loadA loadB : MachineState)
      (dA : MachineState.LdMatrixData loadAInstruction) (dB : MachineState.LdMatrixData loadBInstruction),
      runNative p profile thread larger (e.execution.oracle thread) (82+15*slice)=published ∧
      runNative p profile thread larger (e.execution.oracle thread) (83+15*slice)=loadA ∧
      runNative p profile thread larger (e.execution.oracle thread) (84+15*slice)=loadB ∧
      dA.Valid published loadA (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      dB.Valid loadA loadB (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      (∀ (matrix : Fin 4) (half : Fin 2),
        dA.values matrix half=aInputTile p initial a b pre thread active slice before
          (mma16816A ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩).row
          (mma16816A ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩).column) ∧
      (∀ (matrix : Fin 2) (half : Fin 2),
        dB.values matrix half=bInputTile p initial a b pre thread active slice before
          (mma16816B ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩).row
          (mma16816B ((geometry p).threadId thread).lane ⟨2*matrix.val+half.val,by omega⟩).column) := by
  obtain ⟨published,loadA,loadB,dA,dB,runPublished,runA,runB,validA,validB,bytesA,bytesB⟩:=
    consistent_actual_slice_input_bytes p profile initial a b pre larger extension e complete w constraints thread active slice before
  exact ⟨published,loadA,loadB,dA,dB,runPublished,runA,runB,validA,validB,
    a_component_values_from_input_bytes p initial a b pre thread active slice before published loadA
      (e.execution.oracle thread) dA validA bytesA,
    b_component_values_from_input_bytes p initial a b pre thread active slice before loadA loadB
      (e.execution.oracle thread) dB validB bytesB⟩

#print axioms consistent_actual_slice_matrix_values
end AmpereTiledMatmul.NativeFrame
