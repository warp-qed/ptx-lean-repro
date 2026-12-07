import Kernels.HopperMatmulParam.SourceCopyMatrixWritesProof
import Kernels.HopperMatmulParam.WitnessGraphInitialReadValueProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Proof evidence for already executed reads of immutable input storage.
This is neither an admission guard nor a replacement memory-model axiom. -/
structure SourceInitialReadFacts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness) : Prop where
  initialReads : ∀ (id : Nat) (byte : PhysicalByte) (value : SymbolicByte),
    (w.graph e).toByteGraph.reads id byte value →
    byte.allocation≠2 → byte.allocation≠6 → initial byte=value

theorem Witness.matrix_source_initial_read_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) :
    SourceInitialReadFacts p profile initial (Witness.matrixObserved p profile initial a b pre) w := by
  exact ⟨Witness.matrix_graph_read_initial p profile initial a b pre w⟩

theorem source_read_bytes_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (offset : Nat)
    (payload : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (span : offset+payload.size≤p.byteLength buffer)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 ((p.pointer buffer).toNat+offset)) payload payload.size=.ok access)
    (notOutput : buffer.allocation≠2) (notShared : buffer.allocation≠6)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (read : operation.read=some access)
    (i : Fin access.footprint.size) :
    access.payload i=initial ⟨buffer.allocation,offset+i.val⟩ := by
  have layout:=source_access_byte_layout p initial a b pre thread buffer offset payload access span made i
  have reads : (w.graph e).toByteGraph.reads id ⟨buffer.allocation,offset+i.val⟩ (access.payload i):=
    ⟨operation,found,access,read,access.footprint.byteAt i,access.atAddress_byteAt i,layout⟩
  exact (facts.initialReads id ⟨buffer.allocation,offset+i.val⟩ (access.payload i) reads notOutput notShared).symm

theorem actual_a_source_element_bytes_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p)) (row : Fin 64) (k : Fin (inner p))
    (payload : EncodedScalar) (two : payload.size=2) (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 (p.a.toNat+2*(row.val*inner p+k.val))) payload payload.size=.ok access)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (read : operation.read=some access) :
    ∃ size : access.footprint.size=2,
      ∀ i : Fin access.footprint.size,access.payload i=realBytes .f16 (a row k) (i.cast size) := by
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,rest⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread) .global _ _ payload.size access made
  have size : access.footprint.size=2:=sizeEq.trans two
  have cellBound:=matrix_cell_bound 64 (inner p) row k
  have span : 2*(row.val*inner p+k.val)+payload.size≤p.byteLength .a:=by
    change 2*(row.val*inner p+k.val)+payload.size≤2*(64*inner p)
    rw [two]
    omega
  refine ⟨size,?_⟩
  intro i
  have bytes:=source_read_bytes_of_initial_reads p profile initial a b pre e admission complete w facts thread
    .a (2*(row.val*inner p+k.val)) payload access span made (by decide) (by decide) id operation found read i
  exact bytes.trans (pre_input_a_element_byte p initial a b pre row k (i.cast size))

theorem actual_b_source_element_bytes_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p)) (k : Fin (inner p)) (column : Fin 8)
    (payload : EncodedScalar) (two : payload.size=2) (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 (p.b.toNat+2*(column.val*inner p+k.val))) payload payload.size=.ok access)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (read : operation.read=some access) :
    ∃ size : access.footprint.size=2,
      ∀ i : Fin access.footprint.size,access.payload i=realBytes .f16 (b k column) (i.cast size) := by
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,rest⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread) .global _ _ payload.size access made
  have size : access.footprint.size=2:=sizeEq.trans two
  have cellBound:=matrix_cell_bound 8 (inner p) column k
  have span : 2*(column.val*inner p+k.val)+payload.size≤p.byteLength .b:=by
    change 2*(column.val*inner p+k.val)+payload.size≤2*(inner p*8)
    rw [two]
    have swapped : 8*inner p=inner p*8:=Nat.mul_comm _ _
    rw [swapped] at cellBound
    omega
  refine ⟨size,?_⟩
  intro i
  have bytes:=source_read_bytes_of_initial_reads p profile initial a b pre e admission complete w facts thread
    .b (2*(column.val*inner p+k.val)) payload access span made (by decide) (by decide) id operation found read i
  exact bytes.trans (pre_input_b_element_byte p initial a b pre k column (i.cast size))

theorem actual_tma_a_element_write_value_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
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
    actual_a_source_element_bytes_of_initial_reads p profile initial a b pre e admission complete w facts thread
      row (tileReductionIndex p slice sliceBound k)
      payload two read madeRead id _ memoryHere rfl
  obtain ⟨writeSize,writeValue⟩:=tma_payload_real_transport p initial thread spec
    (BitVec.ofNat 64 (p.a.toNat+2*(row.val*inner p+(16*slice+k.val))))
    ((aMap p).sharedByte destination (row.val*16+k.val)) payload read write madeRead madeWrite
    (a row (tileReductionIndex p slice sliceBound k)) readSize readValue
  exact ⟨payload,read,write,writeSize,oracle,two,madeRead,madeWrite,ordinaryCursor,pieceEq,writeValue⟩

theorem actual_tma_b_element_write_value_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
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
    actual_b_source_element_bytes_of_initial_reads p profile initial a b pre e admission complete w facts thread
      (tileReductionIndex p slice sliceBound k) column
      payload two read madeRead id _ memoryHere rfl
  obtain ⟨writeSize,writeValue⟩:=tma_payload_real_transport p initial thread spec
    (BitVec.ofNat 64 (p.b.toNat+2*(column.val*inner p+(16*slice+k.val))))
    ((bMap p).sharedByte destination (column.val*16+k.val)) payload read write madeRead madeWrite
    (b (tileReductionIndex p slice sliceBound k) column) readSize readValue
  exact ⟨payload,read,write,writeSize,oracle,two,madeRead,madeWrite,ordinaryCursor,pieceEq,writeValue⟩

theorem TmaTransfer.a_element_values_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) spec state next)
    (slice : Nat) (sliceBound : slice<p.slices.toNat) (coordinate : BitVec 32)
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 0))
    (knownX : (state.operand (geometry p) thread spec.x >>= MachineState.bits 32)=.ok coordinate)
    (knownY : (state.operand (geometry p) thread spec.y >>= MachineState.bits 32)=.ok 0)
    (signed : coordinate.toInt=16*(slice:Int))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    ∃ destination,
      state.memoryPointer (geometry p) thread spec.destination=.ok destination ∧
      ∀ (row : Fin 64) (k : Fin 16),
        ∃ (payload : EncodedScalar) (write : MemoryAccess SymbolicByte) (writeSize : write.footprint.size=2),
          payload.size=2 ∧
          MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
            ((aMap p).sharedByte destination (row.val*16+k.val)) payload payload.size=.ok write ∧
          (⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(row.val*16+k.val)+2),
            .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩ : Event SymbolicByte)∈next.events ∧
          ∀ i : Fin write.footprint.size,write.payload i=realBytes .f16 (a row (tileReductionIndex p slice sliceBound k)) (i.cast writeSize) := by
  obtain ⟨x,y,destination,barrier,descriptor,effects,query,xRead,yRead,
    destinationRead,barrierRead,descriptorRead,elements,events,nextQuery⟩:=
    transfer.fixed_descriptor_data p initial a b pre thread (e.execution.oracle thread)
      spec state next 0 knownMap
  change state.tma2DElements (geometry p) thread (memory p initial) (e.execution.oracle thread)
    spec (aMap p) x.toInt y.toInt destination state.query=.ok (query,effects) at elements
  have xEq:=Except.ok.inj (xRead.symm.trans knownX)
  subst x
  have yEq:=Except.ok.inj (yRead.symm.trans knownY)
  subst y
  change state.tma2DElements (geometry p) thread (memory p initial) (e.execution.oracle thread)
    spec (aMap p) coordinate.toInt 0 destination state.query=.ok (query,effects) at elements
  rw [signed] at elements
  have effectsInNext : effects⊆next.events:=by
    intro event member
    rw [events]
    simp only [tma2DEvents,List.mem_append]
    exact Or.inr (Or.inl (Or.inr member))
  refine ⟨destination,destinationRead,?_⟩
  intro row k
  have elementBound : (row.val*16+k.val)<(aMap p).elements:=by
    simp only [aMap,tileMap,TensorMap2D.elements,TensorMap2D.rows]
    norm_num
    omega
  obtain ⟨q,reversed,n,piece,step,inEffects⟩:=
    MachineState.tma2DElements_has_actual_element state (geometry p) thread (memory p initial) (e.execution.oracle thread)
      spec (aMap p) (16*(slice:Int)) 0 destination query effects elements (row.val*16+k.val) elementBound
  have pieceInThread : piece⊆e.execution.threadEvents thread:=
    fun _ member=>inThread (effectsInNext (inEffects member))
  obtain ⟨payload,read,write,writeSize,oracle,two,madeRead,madeWrite,queries,pieceEq,writeValue⟩:=
    actual_tma_a_element_write_value_of_initial_reads p profile initial a b pre e admission complete w facts
      thread state spec slice sliceBound row k destination q n reversed piece step pieceInThread
  refine ⟨payload,write,writeSize,two,madeWrite,?_,writeValue⟩
  apply effectsInNext
  apply inEffects
  rw [pieceEq]
  simp

theorem TmaTransfer.b_element_values_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) spec state next)
    (slice : Nat) (sliceBound : slice<p.slices.toNat) (coordinate : BitVec 32)
    (knownMap : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 128))
    (knownX : (state.operand (geometry p) thread spec.x >>= MachineState.bits 32)=.ok coordinate)
    (knownY : (state.operand (geometry p) thread spec.y >>= MachineState.bits 32)=.ok 0)
    (signed : coordinate.toInt=16*(slice:Int))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    ∃ destination,
      state.memoryPointer (geometry p) thread spec.destination=.ok destination ∧
      ∀ (column : Fin 8) (k : Fin 16),
        ∃ (payload : EncodedScalar) (write : MemoryAccess SymbolicByte) (writeSize : write.footprint.size=2),
          payload.size=2 ∧
          MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) spec.destinationSpace
            ((bMap p).sharedByte destination (column.val*16+k.val)) payload payload.size=.ok write ∧
          (⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*(column.val*16+k.val)+2),
            .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩ : Event SymbolicByte)∈next.events ∧
          ∀ i : Fin write.footprint.size,write.payload i=realBytes .f16 (b (tileReductionIndex p slice sliceBound k) column) (i.cast writeSize) := by
  obtain ⟨x,y,destination,barrier,descriptor,effects,query,xRead,yRead,
    destinationRead,barrierRead,descriptorRead,elements,events,nextQuery⟩:=
    transfer.fixed_descriptor_data p initial a b pre thread (e.execution.oracle thread)
      spec state next 1 knownMap
  change state.tma2DElements (geometry p) thread (memory p initial) (e.execution.oracle thread)
    spec (bMap p) x.toInt y.toInt destination state.query=.ok (query,effects) at elements
  have xEq:=Except.ok.inj (xRead.symm.trans knownX)
  subst x
  have yEq:=Except.ok.inj (yRead.symm.trans knownY)
  subst y
  change state.tma2DElements (geometry p) thread (memory p initial) (e.execution.oracle thread)
    spec (bMap p) coordinate.toInt 0 destination state.query=.ok (query,effects) at elements
  rw [signed] at elements
  have effectsInNext : effects⊆next.events:=by
    intro event member
    rw [events]
    simp only [tma2DEvents,List.mem_append]
    exact Or.inr (Or.inl (Or.inr member))
  refine ⟨destination,destinationRead,?_⟩
  intro column k
  have elementBound : (column.val*16+k.val)<(bMap p).elements:=by
    simp only [bMap,tileMap,TensorMap2D.elements,TensorMap2D.rows]
    norm_num
    omega
  obtain ⟨q,reversed,n,piece,step,inEffects⟩:=
    MachineState.tma2DElements_has_actual_element state (geometry p) thread (memory p initial) (e.execution.oracle thread)
      spec (bMap p) (16*(slice:Int)) 0 destination query effects elements (column.val*16+k.val) elementBound
  have pieceInThread : piece⊆e.execution.threadEvents thread:=
    fun _ member=>inThread (effectsInNext (inEffects member))
  obtain ⟨payload,read,write,writeSize,oracle,two,madeRead,madeWrite,queries,pieceEq,writeValue⟩:=
    actual_tma_b_element_write_value_of_initial_reads p profile initial a b pre e admission complete w facts
      thread state spec slice sliceBound column k destination q n reversed piece step pieceInThread
  refine ⟨payload,write,writeSize,two,madeWrite,?_,writeValue⟩
  apply effectsInNext
  apply inEffects
  rw [pieceEq]
  simp

theorem TmaTransfer.initial_a_tile_writes_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (stage : Fin 2)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec stage 0) state next)
    (knownMap : state.memoryPointer (geometry p) thread (initialTmaSpec stage 0).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 0))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    ATileWrites p initial thread state.instruction (BitVec.ofNat 64 (tileOffset stage 0))
      stage.val (pre_initial_stage_bound p initial a b pre stage) a next.events := by
  have bound:=pre_initial_stage_bound p initial a b pre stage
  have controls:=initial_tma_coordinates p thread state stage 0
  obtain ⟨destination,destinationRead,values⟩:=transfer.a_element_values_of_initial_reads
    p profile initial a b pre e admission complete w facts thread state next (initialTmaSpec stage 0)
    stage.val bound (BitVec.ofNat 32 (16*stage.val)) knownMap controls.1 controls.2.1
    (signed_tile_coordinate p initial a b pre stage.val bound) inThread
  have destinationEq:=Except.ok.inj (destinationRead.symm.trans controls.2.2)
  subst destination
  exact values

theorem TmaTransfer.initial_b_tile_writes_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (stage : Fin 2)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec stage 1) state next)
    (knownMap : state.memoryPointer (geometry p) thread (initialTmaSpec stage 1).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 128))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    BTileWrites p initial thread state.instruction (BitVec.ofNat 64 (tileOffset stage 1))
      stage.val (pre_initial_stage_bound p initial a b pre stage) b next.events := by
  have bound:=pre_initial_stage_bound p initial a b pre stage
  have controls:=initial_tma_coordinates p thread state stage 1
  obtain ⟨destination,destinationRead,values⟩:=transfer.b_element_values_of_initial_reads
    p profile initial a b pre e admission complete w facts thread state next (initialTmaSpec stage 1)
    stage.val bound (BitVec.ofNat 32 (16*stage.val)) knownMap controls.1 controls.2.1
    (signed_tile_coordinate p initial a b pre stage.val bound) inThread
  have destinationEq:=Except.ok.inj (destinationRead.symm.trans controls.2.2)
  subst destination
  exact values

theorem EntrySnapshot.prefill_matrix_writes_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p initial profile thread (e.execution.oracle thread))
    (producer : producerFlag p thread=true) :
    ∃ a0 b0 a1,
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 0 0)
        (expectResult p thread 0 (prefillEntry p thread (runState p profile initial thread (e.execution.oracle thread) 4))) a0 ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 0 1) a0 b0 ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 1 0) (expectResult p thread 1 b0) a1 ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (initialTmaSpec 1 1) a1 snapshot.prefill ∧
      ATileWrites p initial thread
        (expectResult p thread 0 (prefillEntry p thread (runState p profile initial thread (e.execution.oracle thread) 4))).instruction
        (BitVec.ofNat 64 (tileOffset 0 0)) 0 (pre_initial_stage_bound p initial a b pre 0) a a0.events ∧
      BTileWrites p initial thread a0.instruction (BitVec.ofNat 64 (tileOffset 0 1))
        0 (pre_initial_stage_bound p initial a b pre 0) b b0.events ∧
      ATileWrites p initial thread (expectResult p thread 1 b0).instruction (BitVec.ofNat 64 (tileOffset 1 0))
        1 (pre_initial_stage_bound p initial a b pre 1) a a1.events ∧
      BTileWrites p initial thread a1.instruction (BitVec.ofNat 64 (tileOffset 1 1))
        1 (pre_initial_stage_bound p initial a b pre 1) b snapshot.prefill.events := by
  rcases snapshot.prefillData with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,unchanged⟩
  · have maps:=snapshot.prefill_descriptor_pointers p profile initial a b pre
      thread (e.execution.oracle thread) a0 b0 a1 da0 db0 da1 db1
    have prefInThread:=snapshot.prefill_events_in_thread p profile initial e admission complete thread
    have expectSubset : b0.events⊆(expectResult p thread 1 b0).events:=List.subset_append_left _ _
    have b0InThread : b0.events⊆e.execution.threadEvents thread:=
      fun _ member=>prefInThread (db1.events_subset (da1.events_subset (expectSubset member)))
    have a0InThread : a0.events⊆e.execution.threadEvents thread:=
      fun _ member=>b0InThread (db0.events_subset member)
    have a1InThread : a1.events⊆e.execution.threadEvents thread:=
      fun _ member=>prefInThread (db1.events_subset member)
    have a0Values:=da0.initial_a_tile_writes_of_initial_reads p profile initial a b pre e admission complete w facts
      thread _ _ 0 maps.1 a0InThread
    have b0Values:=db0.initial_b_tile_writes_of_initial_reads p profile initial a b pre e admission complete w facts
      thread _ _ 0 maps.2.1 b0InThread
    have a1Values:=da1.initial_a_tile_writes_of_initial_reads p profile initial a b pre e admission complete w facts
      thread _ _ 1 maps.2.2.1 a1InThread
    have b1Values:=db1.initial_b_tile_writes_of_initial_reads p profile initial a b pre e admission complete w facts
      thread _ _ 1 maps.2.2.2 prefInThread
    exact ⟨a0,b0,a1,da0,db0,da1,db1,a0Values,b0Values,a1Values,b1Values⟩
  · rw [producer] at flag
    cases flag

theorem IterationSnapshot.refill_matrix_writes_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p)) (index : Nat) (counter tripCount : BitVec 32)
    (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p initial profile thread (e.execution.oracle thread) index counter tripCount producer entry)
    (registers : DescriptorRegisters p entry)
    (tripOriginal : tripCount=p.slices) (before : counter.toNat<tripCount.toNat)
    (active : (refillFlag counter tripCount && producer)=true) :
    ∃ first second,
      first=expectResult p thread (stageIndex counter)
        (refillDispatch counter tripCount producer snapshot.computed.final) ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (refillTmaSpec 0) first second ∧
      TmaTransfer p initial thread (e.execution.oracle thread) (refillTmaSpec 1) second snapshot.refilled ∧
      ATileWrites p initial thread first.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 0))
        (counter.toNat+2) (original_refill_slice_bound p initial a b pre counter tripCount producer tripOriginal before active)
        a second.events ∧
      BTileWrites p initial thread second.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 1))
        (counter.toNat+2) (original_refill_slice_bound p initial a b pre counter tripCount producer tripOriginal before active)
        b snapshot.refilled.events := by
  rcases snapshot.refillData with ⟨enabled,first,second,firstEq,da,db⟩ | ⟨disabled,unchanged⟩
  · have maps:=snapshot.refill_descriptor_pointers p initial profile thread (e.execution.oracle thread)
      index counter tripCount producer entry registers first second firstEq da
    have bound:=original_refill_slice_bound p initial a b pre counter tripCount producer tripOriginal before active
    have range : tripCount.toNat≤2^27:=by rw [tripOriginal];exact pre_slice_bound p initial a b pre
    have signed : (refillX counter).toInt=16*((counter.toNat+2:Int)):=by
      rw [refill_x_word counter tripCount range before]
      exact signed_tile_coordinate p initial a b pre (counter.toNat+2) bound
    have firstX : first.registers 10=some (.bits 32 (refillX counter)):=by
      rw [firstEq]
      exact active_refill_x_register counter tripCount producer snapshot.computed.final active
    have secondX : second.registers 10=some (.bits 32 (refillX counter)):=
      (congrFun da.registers 10).trans firstX
    have firstPointer (role : Fin 2) :
        first.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)):=by
      rw [firstEq]
      exact (refill_dispatch_pointer_register counter tripCount producer snapshot.computed.final role).trans
        (snapshot.computed.tma_pointer_register role)
    have secondPointer (role : Fin 2) :
        second.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)):=
      (congrFun da.registers (11+role.val)).trans (firstPointer role)
    have refilledInThread:=snapshot.refill_events_in_thread p profile initial e admission complete thread
      index counter tripCount producer entry
    have secondInThread : second.events⊆e.execution.threadEvents thread:=
      fun _ member=>refilledInThread (db.events_subset member)
    have coordsA:=refill_tma_coordinates p thread first 0 (refillX counter) firstX
    have coordsB:=refill_tma_coordinates p thread second 1 (refillX counter) secondX
    have aValues : ATileWrites p initial thread first.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 0))
        (counter.toNat+2) bound a second.events:=by
      obtain ⟨destination,destinationRead,values⟩:=da.a_element_values_of_initial_reads p profile initial a b pre
        e admission complete w facts thread first second (refillTmaSpec 0) (counter.toNat+2) bound
        (refillX counter) maps.1 coordsA.1 coordsA.2 signed secondInThread
      have destinationEq:=Except.ok.inj (destinationRead.symm.trans
        (refill_tma_destination p thread first counter 0 (firstPointer 0)))
      subst destination
      exact values
    have bValues : BTileWrites p initial thread second.instruction (BitVec.ofNat 64 (tileOffset (stageIndex counter) 1))
        (counter.toNat+2) bound b snapshot.refilled.events:=by
      obtain ⟨destination,destinationRead,values⟩:=db.b_element_values_of_initial_reads p profile initial a b pre
        e admission complete w facts thread second snapshot.refilled (refillTmaSpec 1) (counter.toNat+2) bound
        (refillX counter) maps.2 coordsB.1 coordsB.2 signed refilledInThread
      have destinationEq:=Except.ok.inj (destinationRead.symm.trans
        (refill_tma_destination p thread second counter 1 (secondPointer 1)))
      subst destination
      exact values
    exact ⟨first,second,firstEq,da,db,aValues,bValues⟩
  · rw [disabled] at active
    cases active

theorem SourceMapControlIteration.refill_matrix_data_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (producer : Bool)
    (iteration : SourceIteration)
    (actual : SourceMapControlIteration p initial profile thread (e.execution.oracle thread) tripCount producer iteration)
    (tripOriginal : tripCount=p.slices) (before : iteration.1.toNat<tripCount.toNat) :
    SourceRefillMatrixData p profile initial a b e thread tripCount producer iteration := by
  obtain ⟨index,entry,snapshot,pc,running,clock,maps⟩:=actual
  refine ⟨index,entry,snapshot,clock,?_⟩
  intro active
  have bound:=original_refill_slice_bound p initial a b pre iteration.1 tripCount producer tripOriginal before active
  obtain ⟨first,second,firstEq,da,db,aValues,bValues⟩:=
    snapshot.refill_matrix_writes_of_initial_reads p profile initial a b pre e admission complete w facts thread
      index iteration.1 tripCount producer entry maps tripOriginal before active
  exact ⟨bound,first,second,firstEq,da,db,aValues,bValues⟩

theorem source_copy_matrix_writes_of_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (facts : SourceInitialReadFacts p profile initial e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log) :
    SourceCopyMatrixWrites p initial a b (e.execution.threadEvents (coord p 0)) site := by
  have siteBound:=source_copy_site_tile_bound p profile initial a b pre e w inventory site member
  by_cases early : site.1 < 2
  · have producer : producerFlag p (coord p 0)=true :=
      (producer_iff_thread_zero p (coord p 0)).mpr rfl
    obtain ⟨a0,b0,a1,da0,db0,da1,db1,a0Writes,b0Writes,a1Writes,b1Writes⟩:=
      snapshot.entry.prefill_matrix_writes_of_initial_reads p profile initial a b pre e admitted
        complete w facts (coord p 0) producer
    have fixed:=actual_fixed_entry p profile initial a b pre (coord p 0) (e.execution.oracle (coord p 0))
    change runState p profile initial (coord p 0) (e.execution.oracle (coord p 0)) 4=fixedEntry p (coord p 0) at fixed
    have entryClock : (prefillEntry p (coord p 0)
        (runState p profile initial (coord p 0) (e.execution.oracle (coord p 0)) 4)).instruction=13 := by
      rw [fixed,prefill_entry_producer_clock p (coord p 0) (fixedEntry p (coord p 0)) producer]
      rfl
    have firstClock : (expectResult p (coord p 0) 0 (prefillEntry p (coord p 0)
        (runState p profile initial (coord p 0) (e.execution.oracle (coord p 0)) 4))).instruction=14 := by
      change (prefillEntry p (coord p 0) (runState p profile initial (coord p 0)
        (e.execution.oracle (coord p 0)) 4)).instruction+1=14
      omega
    have secondClock : a0.instruction=15 := by rw [da0.instruction,firstClock]
    have thirdClock : (expectResult p (coord p 0) 1 b0).instruction=17 := by
      change b0.instruction+1=17
      rw [db0.instruction,secondClock]
    have fourthClock : a1.instruction=18 := by rw [da1.instruction,thirdClock]
    have prefInThread:=snapshot.entry.prefill_events_in_thread p profile initial e admitted complete (coord p 0)
    have expectSubset : b0.events⊆(expectResult p (coord p 0) 1 b0).events := List.subset_append_left _ _
    have b0InThread : b0.events⊆e.execution.threadEvents (coord p 0) :=
      fun _ member=>prefInThread (db1.events_subset (da1.events_subset (expectSubset member)))
    have a0InThread : a0.events⊆e.execution.threadEvents (coord p 0) :=
      fun _ member=>b0InThread (db0.events_subset member)
    have a1InThread : a1.events⊆e.execution.threadEvents (coord p 0) :=
      fun _ member=>prefInThread (db1.events_subset member)
    rcases source_copy_site_initial p (coord p 0) p.slices inventory.log site member early with
      ⟨tile,clock⟩ | ⟨tile,clock⟩
    all_goals
      refine ⟨siteBound,?_,?_⟩
      · intro role
        rw [role] at clock
        simp only [Fin.val_zero,Nat.add_zero] at clock
        first
        | simpa [tile,clock,generationStage,firstClock] using a0Writes.mono a0InThread
        | simpa [tile,clock,generationStage,thirdClock] using a1Writes.mono a1InThread
      · intro role
        rw [role] at clock
        simp only [Fin.val_one] at clock
        first
        | simpa [tile,clock,generationStage,secondClock] using b0Writes.mono b0InThread
        | simpa [tile,clock,generationStage,fourthClock] using b1Writes.mono prefInThread
  · obtain ⟨counter,clock,inLog,enabled,tile,issueClock⟩:=
      source_copy_site_refill p (coord p 0) p.slices inventory.log site member (by omega)
    have positive : 0 < p.slices.toNat := by have bound:=pre.atLeastTwoSlices;omega
    have before:=inventory.trace.member_counter_bound (by simpa using positive) (counter,clock) inLog
    have data:=SourceMapControlIteration.refill_matrix_data_of_initial_reads p profile initial a b pre
      e admitted complete w facts (coord p 0) p.slices true (counter,clock)
      (inventory.actual _ inLog) rfl before
    obtain ⟨index,entry,iteration,cta,copies⟩:=data
    obtain ⟨bound,first,second,firstEq,da,db,aWrites,bWrites⟩:=copies (by simp [enabled])
    have firstClock : first.instruction=clock+7 := by
      rw [firstEq]
      change (refillDispatch counter p.slices true iteration.computed.final).instruction+1=_
      rw [iteration.refill_cta_clock (by simp [enabled]),cta]
    have secondClock : second.instruction=clock+8 := by rw [da.instruction,firstClock]
    have refilledInThread:=iteration.refill_events_in_thread p profile initial e admitted complete
      (coord p 0) index counter p.slices true entry
    have secondInThread : second.events⊆e.execution.threadEvents (coord p 0) :=
      fun _ member=>refilledInThread (db.events_subset member)
    have stage : generationStage site.1=stageIndex counter := by
      apply Fin.ext
      change site.1%2=counter.toNat%2
      omega
    have refillStage : generationStage (counter.toNat+2)=stageIndex counter := by
      simpa only [tile] using stage
    refine ⟨siteBound,?_,?_⟩
    · intro role
      have actualClock : site.2.2=first.instruction := by
        rw [role] at issueClock
        simp only [Fin.val_zero,Nat.add_zero] at issueClock
        omega
      simpa only [tile,refillStage,actualClock] using aWrites.mono secondInThread
    · intro role
      have actualClock : site.2.2=second.instruction := by
        rw [role] at issueClock
        simp only [Fin.val_one] at issueClock
        omega
      simpa only [tile,refillStage,actualClock] using bWrites.mono refilledInThread

#print axioms source_read_bytes_of_initial_reads
#print axioms actual_a_source_element_bytes_of_initial_reads
#print axioms actual_b_source_element_bytes_of_initial_reads
#print axioms actual_tma_a_element_write_value_of_initial_reads
#print axioms actual_tma_b_element_write_value_of_initial_reads
#print axioms TmaTransfer.a_element_values_of_initial_reads
#print axioms TmaTransfer.b_element_values_of_initial_reads
#print axioms TmaTransfer.initial_a_tile_writes_of_initial_reads
#print axioms TmaTransfer.initial_b_tile_writes_of_initial_reads
#print axioms EntrySnapshot.prefill_matrix_writes_of_initial_reads
#print axioms IterationSnapshot.refill_matrix_writes_of_initial_reads
#print axioms SourceMapControlIteration.refill_matrix_data_of_initial_reads
#print axioms source_copy_matrix_writes_of_initial_reads
#print axioms Witness.matrix_source_initial_read_facts
end HopperMatmulParam
