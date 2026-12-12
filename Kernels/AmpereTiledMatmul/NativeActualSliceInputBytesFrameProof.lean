import Kernels.AmpereTiledMatmul.NativeComponentAInputValueFrameProof
import Kernels.AmpereTiledMatmul.ActualSliceInputBytesProof
import Kernels.AmpereTiledMatmul.NativeActualSliceMatrixRecordsFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_actual_slice_input_bytes (p : Params) (profile : MachineProfile)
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
      AComponentInputBytes p initial thread slice dA ∧ BComponentInputBytes p initial thread slice dB := by
  obtain ⟨published,loadA,loadB,dA,dB,controlA,controlB,runPublished,runA,runB,validA,validB,
    pcA,pcB,clockA,clockB,actualA,actualB,readsA,readsB⟩:=
    consistent_actual_slice_matrix_records p profile initial a b pre larger extension e complete w constraints thread active slice before
  refine ⟨published,loadA,loadB,dA,dB,runPublished,runA,runB,validA,validB,?_,?_⟩
  · intro matrix half
    obtain ⟨readId,here,size,_⟩:=readsA (ldMatrixComponentIndex .four matrix half)
    refine ⟨size,?_⟩
    have clock : published.instruction=75+15*slice+8:=by omega
    exact actual_a_component_input_bytes p profile initial a b pre larger extension e complete w constraints thread active
      slice before published dA pcA clock controlA readId actualA matrix half here size
  · intro matrix half
    obtain ⟨readId,here,size,_⟩:=readsB (ldMatrixComponentIndex .two matrix half)
    refine ⟨size,?_⟩
    have clock : loadA.instruction=75+15*slice+9:=by omega
    exact actual_b_component_input_bytes p profile initial a b pre larger extension e complete w constraints thread active
      slice before loadA dB pcB clock controlB readId actualB matrix half here size

#print axioms consistent_actual_slice_input_bytes
end AmpereTiledMatmul.NativeFrame
