import Kernels.AmpereTiledMatmul.NativeSliceCopyDataFrameProof
import Kernels.AmpereTiledMatmul.SliceCopyClassesProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every real K slice carries its actual A/B copy identities and payloads.
Values come from proved input read laws and common positive-byte transport;
real running prefixes supply membership and bounds without numeric Post. -/
theorem actual_slice_copy_write_classes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ (writeA writeB : MemoryAccess SymbolicByte)
      (sizeA : writeA.footprint.size=16) (sizeB : writeB.footprint.size=8)
      (effectA effectB : Nat) (eventA eventB : Event SymbolicByte),
      (w.graph e).event? effectA=some eventA ∧ (w.graph e).event? effectB=some eventB ∧
      SharedCopyWriteAt p thread false (78+15*slice) eventA writeA ∧
      SharedCopyWriteAt p thread true (79+15*slice) eventB writeB ∧
      (∀ i : Fin writeA.footprint.size,writeA.payload i=initial ⟨0,aCopyByteOffset p thread slice (i.cast sizeA)⟩) ∧
      (∀ i : Fin writeB.footprint.size,writeB.payload i=initial ⟨1,bCopyByteOffset p thread slice (i.cast sizeB)⟩) := by
  obtain ⟨copyStart,afterA,afterB,readA,readB,writeA,writeB,queryA,queryB,runStart,runA,runB,dataA,dataB,events,allocationA,allocationB,afterRunning,copyClock⟩:=
    actual_slice_copies p profile initial a b pre larger extension e complete w constraints thread active slice before
  have running : (runNative p profile thread larger (e.execution.oracle thread) (79+15*slice)).status=.running:=by
    rw [runB];exact afterRunning
  have prefixBound : 79+15*slice≤e.execution.steps thread:=Nat.le_of_lt
    (MachineState.running_index_before_exit program (geometry p) thread profile larger
      (e.execution.oracle thread) (e.execution.steps thread) (79+15*slice) (complete thread) running)
  have membersA : ∀ event∈cpAsyncEvents ((geometry p).threadId thread) copyStart.instruction (some readA) writeA,
      event∈afterB.events:=by
    intro event member
    rw [events]
    exact List.mem_append_left _ (List.mem_append_right _ member)
  have membersB : ∀ event∈cpAsyncEvents ((geometry p).threadId thread) (copyStart.instruction+1) (some readB) writeB,
      event∈afterB.events:=by
    intro event member
    rw [events]
    exact List.mem_append_right _ member
  obtain ⟨_,sizeA,_,valuesA⟩:=a_copy_values_from_actual_prefix p profile initial a b pre larger extension e complete w constraints
    thread active slice before copyStart readA writeA queryA copyStart.instruction dataA
    (79+15*slice) afterB prefixBound runB membersA
  obtain ⟨_,sizeB,_,valuesB⟩:=b_copy_values_from_actual_prefix p profile initial a b pre larger extension e complete w constraints
    thread active slice before afterA readB writeB queryB (copyStart.instruction+1) dataB
    (79+15*slice) afterB prefixBound runB membersB
  obtain ⟨_,effectA,_,_,actualA,_,_⟩:=observed_copy_issue_write p profile initial larger e w
    (extended_kernel_admitted p profile initial a b pre larger extension) thread
    (79+15*slice) afterB prefixBound runB copyStart.instruction (some readA) writeA membersA
  obtain ⟨_,effectB,_,_,actualB,_,_⟩:=observed_copy_issue_write p profile initial larger e w
    (extended_kernel_admitted p profile initial a b pre larger extension) thread
    (79+15*slice) afterB prefixBound runB (copyStart.instruction+1) (some readB) writeB membersB
  have clock : copyStart.instruction=78+15*slice:=copyClock
  have clockB : copyStart.instruction+1=79+15*slice:=by rw [clock];omega
  rw [clock] at actualA
  rw [clockB] at actualB
  have shapeA:=copy_evidence_destination_shape p thread copyStart (e.execution.oracle thread) copyAInstruction _ _ 16
    (some readA) writeA queryA dataA
  have shapeB:=copy_evidence_destination_shape p thread afterA (e.execution.oracle thread) copyBInstruction _ _ 8
    (some readB) writeB queryB dataB
  refine ⟨writeA,writeB,sizeA,sizeB,effectA,effectB,_,_,actualA,actualB,?_,?_,valuesA,valuesB⟩
  · exact ⟨rfl,rfl,shapeA.1,shapeA.2.1,shapeA.2.2⟩
  · exact ⟨rfl,rfl,shapeB.1,shapeB.2.1,shapeB.2.2⟩

#print axioms actual_slice_copy_write_classes
end AmpereTiledMatmul.NativeFrame
