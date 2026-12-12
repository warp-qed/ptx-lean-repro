import Kernels.AmpereTiledMatmul.NativeActualSliceMmaEventFrameProof
import Kernels.AmpereTiledMatmul.MmaSourceIdentityProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- An arbitrary actual record at this source slice is identified with the
real successful MMA data at that same point, so the proved operands apply. -/
theorem graph_source_mma_operands (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (id : Nat) (record : Mma16816Record)
    (found : (w.graph e).mma16816? id=some (⟨(geometry p).threadId thread,85+15*slice,0,0⟩,record)) :
    MmaInputFragments p initial a b pre thread active slice before record := by
  obtain ⟨input,output,d,actualId,runInput,_,valid,_,actual⟩:=
    consistent_actual_slice_mma_event p profile initial a b pre larger extension e complete w constraints thread active slice before
  have recordEq:=(mma_same_point_records (w.graph e) constraints.programPoints id actualId _ _ _ found actual).2
  rw [recordEq]
  exact consistent_actual_slice_mma_record_operands p profile initial a b pre larger extension e complete w constraints
    thread active slice before input output d runInput valid

#print axioms mma_generation_of_actual
#print axioms graph_source_mma_operands
end AmpereTiledMatmul.NativeFrame
