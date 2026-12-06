import Kernels.HopperMatmulParam.InputElementValueProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def tileReductionIndex (p : Params) (slice : Nat) (bound : slice<p.slices.toNat)
    (k : Fin 16) : Fin (inner p) :=
  ⟨16*slice+k.val,by unfold inner;omega⟩

theorem thread_memory_event_in_same_graph (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (member : event∈e.execution.threadEvents thread) (memoryHere : event.memory?=some operation) :
    ∃ id,(w.graph e).event? id=some event ∧ (w.graph e).memory? id=some operation := by
  have raw : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,member⟩
  have observed : event∈e.events:=by
    simp only [ObservedExecution.events]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ raw))
  obtain ⟨id,found⟩:=List.mem_iff_getElem?.mp observed
  change (w.graph e).event? id=some event at found
  refine ⟨id,found,?_⟩
  change ((w.graph e).event? id).bind Event.memory?=some operation
  rw [found]
  exact memoryHere

/-- The actual incoming TMA read and write constructors use the same
encoded payload. Transfer the proved source-read real fragments to the
actual shared write without imposing an Oracle value. -/
theorem tma_payload_real_transport
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (spec : Tma2DInstruction)
    (source destination : BitVec 64) (payload : EncodedScalar)
    (read write : MemoryAccess SymbolicByte)
    (madeRead : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      .global source payload payload.size=.ok read)
    (madeWrite : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      spec.destinationSpace destination payload payload.size=.ok write)
    (value : ℝ) (readSize : read.footprint.size=2)
    (readValue : ∀ i : Fin read.footprint.size,read.payload i=realBytes .f16 value (i.cast readSize)) :
    ∃ writeSize : write.footprint.size=2,
      ∀ i : Fin write.footprint.size,write.payload i=realBytes .f16 value (i.cast writeSize) := by
  obtain ⟨_,_,_,_,readPayloadSize,readPayload,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread)
      .global source payload payload.size read madeRead
  obtain ⟨_,_,_,_,writePayloadSize,writePayload,_⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread)
      spec.destinationSpace destination payload payload.size write madeWrite
  have sameSize : write.footprint.size=read.footprint.size:=writePayloadSize.trans readPayloadSize.symm
  have writeSize : write.footprint.size=2:=sameSize.trans readSize
  refine ⟨writeSize,?_⟩
  intro i
  let j : Fin read.footprint.size:=i.cast sameSize
  have r:=read.payload_apply_of_heq payload.bytes readPayloadSize readPayload j
  have s:=write.payload_apply_of_heq payload.bytes writePayloadSize writePayload i
  have indices : i.cast writePayloadSize=j.cast readPayloadSize:=Fin.ext rfl
  calc
    write.payload i=read.payload j:=s.trans ((congrArg payload.bytes indices).trans r.symm)
    _=realBytes .f16 value (j.cast readSize):=readValue j
    _=realBytes .f16 value (i.cast writeSize):=by congr 1

#print axioms thread_memory_event_in_same_graph
#print axioms tma_payload_real_transport
end HopperMatmulParam
