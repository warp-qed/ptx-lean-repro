import Kernels.HopperMatmulParam.TaggedOutputWriteProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem StoreTrace.element_event
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    ∀ element : Fin 4,element.val < count →
      ∃ access : MemoryAccess SymbolicByte,
        MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
          (pointer+BitVec.ofNat 64 (outputDelta element))
          ⟨4,by decide,realBytes .f32 (values element)⟩ 4=.ok access ∧
        (⟨.program ⟨(geometry p).threadId thread,entry.instruction+element.val,0,0⟩,
          .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,
            none,some access⟩⟩ : Event SymbolicByte)∈final.events := by
  induction trace with
  | empty=>intro element before;omega
  | @write count state tail bound access valid ih=>
    intro element before
    by_cases old : element.val < count
    · obtain ⟨previous,made,member⟩:=ih element old
      exact ⟨previous,made,List.mem_append_left _ member⟩
    · have elementEq : element=⟨count,bound⟩ := Fin.ext (show element.val=count by omega)
      cases elementEq
      refine ⟨access,valid,?_⟩
      change _∈state.events++[_]
      apply List.mem_append_right
      have clock:=tail.frame.2.2.2.1
      simp only [clock,List.mem_singleton]

/-- Each allocated output byte has a real source store in this already
complete execution. This is coverage, not a fabricated non-vacuity run. -/
theorem graph_output_byte_has_write
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (byte : Fin 2048) :
    ∃ write value,(w.graph e).toByteGraph.writes write ⟨2,byte.val⟩ value := by
  let row : Fin 64:=⟨byte.val/4/8,by have h:=byte.isLt;omega⟩
  let column : Fin 8:=⟨byte.val/4%8,Nat.mod_lt _ (by decide)⟩
  let index : Fin 4:=⟨byte.val%4,Nat.mod_lt _ (by decide)⟩
  let owner:=wgmma64COwner 0 row column
  let thread:=coord p owner.1
  let element : Fin 4:=owner.2
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  obtain ⟨access,made,member⟩:=snapshot.output.trace.element_event element element.isLt
  have output:=(snapshot.entry.fixed_inputs p initial profile a b pre thread (e.execution.oracle thread)).2.2.1
  have actualMade:=made
  rw [output] at actualMade
  obtain ⟨address,resolved,space,base,size,rest⟩:=MachineState.makeMemoryAccess_sound
    (memory p initial) ((geometry p).threadId thread) .global _ _ 4 access actualMade
  let i : Fin access.footprint.size:=index.cast size.symm
  have layout:=actual_output_store_byte_position p initial a b pre thread element
    (snapshot.values element) access actualMade i
  have coordinate : wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element=
      (⟨row,column⟩ : MatrixPosition 64 8) := by
    change wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId (coord p owner.1))) owner.2=_
    rw [coord_lane]
    exact wgmma64C_covers 0 row column
  have offset : 4*(row.val*8+column.val)+index.val=byte.val := by
    dsimp only [row,column,index]
    omega
  have physicalLayout : (memory p initial).layout (access.footprint.byteAt i)=some ⟨2,byte.val⟩ := by
    simpa only [coordinate,MatrixPosition.row,MatrixPosition.column,i,Fin.val_cast,offset] using layout
  let event : Event SymbolicByte:=
    ⟨.program ⟨(geometry p).threadId thread,
      (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9).instruction+element.val,0,0⟩,
      .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩
  have inThread : event∈e.execution.threadEvents thread := by
    change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events
    rw [snapshot.completedRun]
    exact List.mem_append_left _ member
  have raw : event∈e.execution.events:=(e.execution.event_mem _).mpr ⟨thread,inThread⟩
  have observed : event∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨write,here⟩:=List.mem_iff_getElem?.mp observed
  have graphHere : (w.graph e).event? write=some event:=here
  have found : (w.graph e).memory? write=some
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩ := by
    simp [ExecutionGraph.memory?,graphHere,event,Event.memory?]
  exact ⟨write,access.payload i,_,found,access,rfl,
    access.footprint.byteAt i,access.atAddress_byteAt i,physicalLayout⟩

#print axioms StoreTrace.element_event
#print axioms graph_output_byte_has_write
end HopperMatmulParam
