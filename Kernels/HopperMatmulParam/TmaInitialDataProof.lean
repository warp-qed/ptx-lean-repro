import Kernels.HopperMatmulParam.TmaSourceCoordinateProof
import Kernels.HopperMatmulParam.TmaTransferWriteValueProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof postconditions for actual shared-write events; these are not
admission or consistency conditions. -/
def ATileWrites (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (instruction : Nat) (destination : BitVec 64) (slice : Nat) (bound : slice<p.slices.toNat)
    (a : Matrix 64 (inner p)) (events : List (Event SymbolicByte)) : Prop :=
  ∀ (row : Fin 64) (k : Fin 16),
    ∃ (payload : EncodedScalar) (write : MemoryAccess SymbolicByte) (writeSize : write.footprint.size=2),
      payload.size=2 ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .sharedCTA
        ((aMap p).sharedByte destination (row.val*16+k.val)) payload payload.size=.ok write ∧
      (⟨.asynchronous ((geometry p).threadId thread) instruction 0 (2*(row.val*16+k.val)+2),
        .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩ :
        Event SymbolicByte)∈events ∧
      ∀ i : Fin write.footprint.size,write.payload i=realBytes .f16 (a row (tileReductionIndex p slice bound k)) (i.cast writeSize)

def BTileWrites (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (instruction : Nat) (destination : BitVec 64) (slice : Nat) (bound : slice<p.slices.toNat)
    (b : Matrix (inner p) 8) (events : List (Event SymbolicByte)) : Prop :=
  ∀ (column : Fin 8) (k : Fin 16),
    ∃ (payload : EncodedScalar) (write : MemoryAccess SymbolicByte) (writeSize : write.footprint.size=2),
      payload.size=2 ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .sharedCTA
        ((bMap p).sharedByte destination (column.val*16+k.val)) payload payload.size=.ok write ∧
      (⟨.asynchronous ((geometry p).threadId thread) instruction 0 (2*(column.val*16+k.val)+2),
        .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩ :
        Event SymbolicByte)∈events ∧
      ∀ i : Fin write.footprint.size,write.payload i=realBytes .f16 (b (tileReductionIndex p slice bound k) column) (i.cast writeSize)

theorem pre_initial_stage_bound (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (stage : Fin 2) :
    stage.val<p.slices.toNat := by
  have positive:=pre.atLeastTwoSlices
  omega

theorem TmaTransfer.initial_a_tile_writes_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (stage : Fin 2)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec stage 0) state next)
    (knownMap : state.memoryPointer (geometry p) thread (initialTmaSpec stage 0).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 0))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    ATileWrites p initial thread state.instruction (BitVec.ofNat 64 (tileOffset stage 0))
      stage.val (pre_initial_stage_bound p initial a b pre stage) a next.events := by
  have bound:=pre_initial_stage_bound p initial a b pre stage
  have controls:=initial_tma_coordinates p thread state stage 0
  obtain ⟨destination,destinationRead,values⟩:=transfer.a_element_values_of_enabled_laws
    p profile initial a b pre e admission complete w laws thread state next (initialTmaSpec stage 0)
    stage.val bound (BitVec.ofNat 32 (16*stage.val)) knownMap controls.1 controls.2.1
    (signed_tile_coordinate p initial a b pre stage.val bound) inThread
  have destinationEq:=Except.ok.inj (destinationRead.symm.trans controls.2.2)
  subst destination
  exact values

theorem TmaTransfer.initial_b_tile_writes_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (stage : Fin 2)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec stage 1) state next)
    (knownMap : state.memoryPointer (geometry p) thread (initialTmaSpec stage 1).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 128))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    BTileWrites p initial thread state.instruction (BitVec.ofNat 64 (tileOffset stage 1))
      stage.val (pre_initial_stage_bound p initial a b pre stage) b next.events := by
  have bound:=pre_initial_stage_bound p initial a b pre stage
  have controls:=initial_tma_coordinates p thread state stage 1
  obtain ⟨destination,destinationRead,values⟩:=transfer.b_element_values_of_enabled_laws
    p profile initial a b pre e admission complete w laws thread state next (initialTmaSpec stage 1)
    stage.val bound (BitVec.ofNat 32 (16*stage.val)) knownMap controls.1 controls.2.1
    (signed_tile_coordinate p initial a b pre stage.val bound) inThread
  have destinationEq:=Except.ok.inj (destinationRead.symm.trans controls.2.2)
  subst destination
  exact values

#print axioms pre_initial_stage_bound
#print axioms TmaTransfer.initial_a_tile_writes_of_enabled_laws
#print axioms TmaTransfer.initial_b_tile_writes_of_enabled_laws
end HopperMatmulParam
