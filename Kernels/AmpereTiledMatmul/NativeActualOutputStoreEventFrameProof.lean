import Kernels.AmpereTiledMatmul.NativeOutputPrefixFrameProof
import Kernels.AmpereTiledMatmul.OutputOwnerUniquenessProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Each original output instruction has its actual generated store ID and
the successful common constructor carrying the now-proved product payload. -/
theorem consistent_actual_output_store_event (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) (i : Fin 4) :
    ∃ (access : MemoryAccess SymbolicByte) (id : Nat),
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (outputStoreAddress p thread i) (outputStorePayload (outputProducts p initial a b pre thread active) i)=.ok access ∧
      (w.graph e).event? id=some
        ⟨.program ⟨(geometry p).threadId thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
         .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩ := by
  obtain ⟨access,made,nextEq⟩:=actual_output_products p profile initial a b pre larger extension e complete w constraints thread active i
  have clock:=(actual_output_store_prefix_clock p profile initial a b pre larger extension e complete w constraints thread active i.val (by omega)).2
  let event : Event SymbolicByte:=
    ⟨.program ⟨(geometry p).threadId thread,92+15*(p.k.toNat/16)+i.val,0,0⟩,
     .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩
  have member : event∈(runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val+1)).events:=by
    rw [nextEq]
    change event∈(runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val)).events++[_]
    apply List.mem_append_right
    simp only [List.mem_singleton]
    change event=⟨.program ⟨(geometry p).threadId thread,
      (runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val)).instruction,0,0⟩,
      .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩
    rw [clock]
  have nextRunning := (actual_output_store_prefix_clock p profile initial a b pre larger extension e complete w constraints thread active (i.val+1) (by omega)).1
  have bound : 91+15*(p.k.toNat/16)+i.val+1≤e.execution.steps thread:=by
    have before:=MachineState.running_index_before_exit program (geometry p) thread profile larger
      (e.execution.oracle thread) (e.execution.steps thread) (91+15*(p.k.toNat/16)+i.val+1)
      (complete thread) nextRunning
    omega
  have admitted:=extended_kernel_admitted p profile initial a b pre larger extension
  obtain ⟨id,actual⟩:=observed_event_of_prefix e admitted thread
    (91+15*(p.k.toNat/16)+i.val+1) bound _ rfl event member
  exact ⟨access,id,made,actual w.rf w.co w.sc⟩

#print axioms consistent_actual_output_store_event
end AmpereTiledMatmul.NativeFrame
