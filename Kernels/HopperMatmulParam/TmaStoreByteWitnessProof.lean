import Common.Proof.Execution.Memory.MemoryAccessRules
import Kernels.HopperMatmulParam.TmaCompletionIssueOrderProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A byte of an actual issued TMA store, selected from its checked access.
The witness is recovered from the real event and layout, not supplied by
the expected matrix result or by the Oracle specification. -/
theorem actual_tma_store_byte_witness
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (clock slot issue : Nat)
    (stage role : Fin 2)
    (issueHere : (w.graph e).asyncIssue? issue=some
      (⟨(geometry p).threadId thread,clock,0,0⟩,
        ⟨⟨(geometry p).threadId thread,clock,0⟩,
          .mbarrier (objectAddress p thread stage) (roleTransferBytes role)⟩))
    (raw : BitVec 64) (payload : EncodedScalar) (write : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      .sharedCTA raw payload payload.size=.ok write)
    (member : (⟨.asynchronous ((geometry p).threadId thread) clock 0 slot,
      .memory ⟨.gpuThread ((geometry p).threadId thread),.store,
        ⟨.weak,none,.async⟩,none,some write⟩⟩ : Event SymbolicByte)
      ∈e.execution.threadEvents thread) :
    ∃ (effect : Nat) (byte : PhysicalByte) (value : SymbolicByte) (address : ByteAddress),
      (w.graph e).toByteGraph.writes effect byte value ∧
      (w.graph e).accessesAddress effect address byte ∧
      (w.graph e).memoryProxy effect .async ∧
      (w.graph e).asyncIssueOrder issue effect := by
  let event : Event SymbolicByte :=
    ⟨.asynchronous ((geometry p).threadId thread) clock 0 slot,
      .memory ⟨.gpuThread ((geometry p).threadId thread),.store,
        ⟨.weak,none,.async⟩,none,some write⟩⟩
  let operation : MemoryOperation SymbolicByte :=
    ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩
  obtain ⟨effect,eventHere,memoryHere⟩:=thread_memory_event_in_same_graph
    p profile initial e w thread event operation member rfl
  let first : Fin write.footprint.size:=⟨0,write.footprint.positive⟩
  obtain ⟨resolved,resolves,space,base,size,bytes,alignment,rawAligned,addressAligned,
    footprint,mapped⟩:=MachineState.makeMemoryAccess_sound
      (memory p initial) ((geometry p).threadId thread) .sharedCTA raw payload payload.size write made
  have existsByte : ∃ byte,(memory p initial).layout (write.footprint.byteAt first)=some byte := by
    cases layout : (memory p initial).layout (write.footprint.byteAt first) with
    | none=>
      have impossible:=mapped first
      simp [layout] at impossible
    | some byte=>exact ⟨byte,rfl⟩
  obtain ⟨byte,layout⟩:=existsByte
  have graphLayout : (w.graph e).layout (write.footprint.byteAt first)=some byte:=layout
  refine ⟨effect,byte,write.payload first,write.footprint.byteAt first,?_,?_,?_,?_⟩
  · exact ⟨operation,memoryHere,write,rfl,
      write.footprint.byteAt first,write.atAddress_byteAt first,graphLayout⟩
  · exact ⟨graphLayout,operation,write,memoryHere,Or.inr rfl,write.footprint.at_mem first⟩
  · exact ⟨operation,memoryHere,rfl⟩
  · refine ⟨⟨_,_,event,issueHere,eventHere,rfl⟩,?_,_,_,issueHere,?_⟩
    · simp [memoryHere]
    · intro impossible
      cases impossible

#print axioms actual_tma_store_byte_witness
end HopperMatmulParam
