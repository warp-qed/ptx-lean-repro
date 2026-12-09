import Common.Proof.Execution.Memory.OrdinaryByteInputRules
import Kernels.HopperMatmulParam.OrdinaryDataInputProof
import Kernels.HopperMatmulParam.TmaElementValueBaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem actual_tma_a_element_write_value_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (state : MachineState) (spec : Tma2DInstruction)
    (slice : Nat) (sliceBound : slice<p.slices.toNat) (row : Fin 64) (k : Fin 16)
    (destination : BitVec 64) (query nextQuery : Nat)
    (reversed : List (List (Event SymbolicByte))) (piece : List (Event SymbolicByte))
    (step : state.tmaElementStep (geometry p) thread (memory p initial) (e.execution.oracle thread) spec (aMap p)
      (16*(slice:Int)) 0 destination (query,reversed) (row.val*16+k.val)=.ok (nextQuery,piece::reversed))
    (inThread : piece⊆e.execution.threadEvents thread) :
    ∃ (payload : EncodedScalar) (read write : MemoryAccess SymbolicByte) (writeSize : write.footprint.size=2),
      e.execution.oracle thread query=.bytes payload.size payload.bytes ∧ payload.size=2 ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (BitVec.ofNat 64 (p.a.toNat+2*(row.val*inner p+(16*slice+k.val)))) payload payload.size=.ok read ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
        ((aMap p).sharedByte destination (row.val*16+k.val)) payload payload.size=.ok write ∧
      nextQuery=query+1 ∧
      piece=[⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(row.val*16+k.val)+1),
      .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.async⟩,some read,none⟩⟩,⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(row.val*16+k.val)+2),
      .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩] ∧
      ∀ i : Fin write.footprint.size,write.payload i=realBytes .f16 (a row (tileReductionIndex p slice sliceBound k)) (i.cast writeSize) := by
  have remainder : (row.val*16+k.val)%16=k.val:=by omega
  have quotient : (row.val*16+k.val)/16=row.val:=by omega
  have source : (aMap p).sourceByte (16*(slice:Int)) 0
      ((row.val*16+k.val)%(aMap p).boxWidth) ((row.val*16+k.val)/(aMap p).boxWidth)=some (p.a.toNat+2*(row.val*inner p+(16*slice+k.val))):=by
    change (aMap p).sourceByte (16*(slice:Int)) 0 ((row.val*16+k.val)%16) ((row.val*16+k.val)/16)=_
    rw [remainder,quotient]
    exact a_source_element p initial a b pre slice sliceBound row k
  obtain ⟨payload,read,write,bytes,madeRead,madeWrite,queries,pieces⟩:=
    MachineState.tmaElementStep_inbounds_provenance state (geometry p) thread (memory p initial)
      (e.execution.oracle thread) spec (aMap p) (16*(slice:Int)) 0 destination query nextQuery
      (row.val*16+k.val) (p.a.toNat+2*(row.val*inner p+(16*slice+k.val))) reversed (piece::reversed) source step
  have pieceEq:= (List.cons.inj pieces).1
  obtain ⟨ordinaryBytes,ordinaryCursor⟩:=MachineState.readMemoryBytes_ordinary_success (memory p initial)
    ((geometry p).threadId thread) (e.execution.oracle thread) query .global _ _ _ payload nextQuery
    (pre_buffer_byte_ordinary p initial a b pre thread .a (by decide)
      (2*(row.val*inner p+(16*slice+k.val))) (by
        have index : 16*slice+k.val < inner p:=by unfold inner;omega
        have cellBound:=matrix_cell_bound 64 (inner p) row
          (tileReductionIndex p slice sliceBound k)
        change 2*(row.val*inner p+(16*slice+k.val))<2*(64*inner p)
        change row.val*inner p+(16*slice+k.val)<64*inner p at cellBound
        
        omega)) bytes
  obtain ⟨two,oracle⟩:=MachineState.readOracleBytes_sound (e.execution.oracle thread) query
    (aMap p).element.bytes (aMap p).element.bytes_positive payload ordinaryBytes
  change payload.size=2 at two
  let sourceEvent : Event SymbolicByte:=⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(row.val*16+k.val)+1),
      .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.async⟩,some read,none⟩⟩
  have member : sourceEvent∈e.execution.threadEvents thread:=by
    apply inThread
    rw [pieceEq]
    simp [sourceEvent]
  obtain ⟨id,eventHere,memoryHere⟩:=thread_memory_event_in_same_graph p profile initial e w thread
    sourceEvent ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.async⟩,some read,none⟩ member rfl
  obtain ⟨readSize,readValue⟩:=
    actual_a_source_element_bytes_of_enabled_laws p profile initial a b pre e admission complete w laws thread
      row (tileReductionIndex p slice sliceBound k)
      payload two read madeRead id _ memoryHere rfl
  obtain ⟨writeSize,writeValue⟩:=tma_payload_real_transport p initial thread spec
    (BitVec.ofNat 64 (p.a.toNat+2*(row.val*inner p+(16*slice+k.val))))
    ((aMap p).sharedByte destination (row.val*16+k.val)) payload read write madeRead madeWrite
    (a row (tileReductionIndex p slice sliceBound k)) readSize readValue
  exact ⟨payload,read,write,writeSize,oracle,two,madeRead,madeWrite,ordinaryCursor,pieceEq,writeValue⟩

theorem actual_tma_b_element_write_value_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (state : MachineState) (spec : Tma2DInstruction)
    (slice : Nat) (sliceBound : slice<p.slices.toNat) (column : Fin 8) (k : Fin 16)
    (destination : BitVec 64) (query nextQuery : Nat)
    (reversed : List (List (Event SymbolicByte))) (piece : List (Event SymbolicByte))
    (step : state.tmaElementStep (geometry p) thread (memory p initial) (e.execution.oracle thread) spec (bMap p)
      (16*(slice:Int)) 0 destination (query,reversed) (column.val*16+k.val)=.ok (nextQuery,piece::reversed))
    (inThread : piece⊆e.execution.threadEvents thread) :
    ∃ (payload : EncodedScalar) (read write : MemoryAccess SymbolicByte) (writeSize : write.footprint.size=2),
      e.execution.oracle thread query=.bytes payload.size payload.bytes ∧ payload.size=2 ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
        (BitVec.ofNat 64 (p.b.toNat+2*(column.val*inner p+(16*slice+k.val)))) payload payload.size=.ok read ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
        ((bMap p).sharedByte destination (column.val*16+k.val)) payload payload.size=.ok write ∧
      nextQuery=query+1 ∧
      piece=[⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(column.val*16+k.val)+1),
      .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.async⟩,some read,none⟩⟩,⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(column.val*16+k.val)+2),
      .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩] ∧
      ∀ i : Fin write.footprint.size,write.payload i=realBytes .f16 (b (tileReductionIndex p slice sliceBound k) column) (i.cast writeSize) := by
  have remainder : (column.val*16+k.val)%16=k.val:=by omega
  have quotient : (column.val*16+k.val)/16=column.val:=by omega
  have source : (bMap p).sourceByte (16*(slice:Int)) 0
      ((column.val*16+k.val)%(bMap p).boxWidth) ((column.val*16+k.val)/(bMap p).boxWidth)=some (p.b.toNat+2*(column.val*inner p+(16*slice+k.val))):=by
    change (bMap p).sourceByte (16*(slice:Int)) 0 ((column.val*16+k.val)%16) ((column.val*16+k.val)/16)=_
    rw [remainder,quotient]
    exact b_source_element p initial a b pre slice sliceBound column k
  obtain ⟨payload,read,write,bytes,madeRead,madeWrite,queries,pieces⟩:=
    MachineState.tmaElementStep_inbounds_provenance state (geometry p) thread (memory p initial)
      (e.execution.oracle thread) spec (bMap p) (16*(slice:Int)) 0 destination query nextQuery
      (column.val*16+k.val) (p.b.toNat+2*(column.val*inner p+(16*slice+k.val))) reversed (piece::reversed) source step
  have pieceEq:= (List.cons.inj pieces).1
  obtain ⟨ordinaryBytes,ordinaryCursor⟩:=MachineState.readMemoryBytes_ordinary_success (memory p initial)
    ((geometry p).threadId thread) (e.execution.oracle thread) query .global _ _ _ payload nextQuery
    (pre_buffer_byte_ordinary p initial a b pre thread .b (by decide)
      (2*(column.val*inner p+(16*slice+k.val))) (by
        have index : 16*slice+k.val < inner p:=by unfold inner;omega
        have cellBound:=matrix_cell_bound 8 (inner p) column
          (tileReductionIndex p slice sliceBound k)
        change 2*(column.val*inner p+(16*slice+k.val))<2*(inner p*8)
        change column.val*inner p+(16*slice+k.val)<8*inner p at cellBound
        rw [Nat.mul_comm (inner p) 8]
        omega)) bytes
  obtain ⟨two,oracle⟩:=MachineState.readOracleBytes_sound (e.execution.oracle thread) query
    (bMap p).element.bytes (bMap p).element.bytes_positive payload ordinaryBytes
  change payload.size=2 at two
  let sourceEvent : Event SymbolicByte:=⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(column.val*16+k.val)+1),
      .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.async⟩,some read,none⟩⟩
  have member : sourceEvent∈e.execution.threadEvents thread:=by
    apply inThread
    rw [pieceEq]
    simp [sourceEvent]
  obtain ⟨id,eventHere,memoryHere⟩:=thread_memory_event_in_same_graph p profile initial e w thread
    sourceEvent ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.async⟩,some read,none⟩ member rfl
  obtain ⟨readSize,readValue⟩:=
    actual_b_source_element_bytes_of_enabled_laws p profile initial a b pre e admission complete w laws thread
      (tileReductionIndex p slice sliceBound k) column
      payload two read madeRead id _ memoryHere rfl
  obtain ⟨writeSize,writeValue⟩:=tma_payload_real_transport p initial thread spec
    (BitVec.ofNat 64 (p.b.toNat+2*(column.val*inner p+(16*slice+k.val))))
    ((bMap p).sharedByte destination (column.val*16+k.val)) payload read write madeRead madeWrite
    (b (tileReductionIndex p slice sliceBound k) column) readSize readValue
  exact ⟨payload,read,write,writeSize,oracle,two,madeRead,madeWrite,ordinaryCursor,pieceEq,writeValue⟩

#print axioms actual_tma_a_element_write_value_of_enabled_laws
#print axioms actual_tma_b_element_write_value_of_enabled_laws
end HopperMatmulParam
