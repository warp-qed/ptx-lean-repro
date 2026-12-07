import Kernels.HopperMatmulParam.SourceCopyAccessConstructorProof
import Kernels.HopperMatmulParam.SourceCopyElementWitnessProof
import Kernels.HopperMatmulParam.SourceSlotIdentityGraphProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
theorem SourceCopyAccesses.element_access_witness
    {p : Params} {initial : InitialMemory}
    {a : Matrix 64 (inner p)} {b : Matrix (inner p) 8}
    {events : List (Event SymbolicByte)} {site : SourceCopySite}
    (writes : SourceCopyAccesses p initial a b events site)
    (element : Nat) (inside : 2*(element+1) ≤ roleTransferBytes site.2.1) :
    ∃ (payload : EncodedScalar) (access : MemoryAccess SymbolicByte),
      access.footprint.size=2 ∧ payload.size=2 ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId (coord p 0))
        .sharedCTA ((inputMap p site.2.1).sharedByte
          (BitVec.ofNat 64 (tileOffset (generationStage site.1) site.2.1)) element)
        payload payload.size=.ok access ∧
      (⟨.asynchronous ((geometry p).threadId (coord p 0)) site.2.2 0 (2*element+2),
        .memory ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,
          none,some access⟩⟩ : Event SymbolicByte)∈events := by
  rcases site with ⟨tile,role,clock⟩
  fin_cases role
  · have bound : element < 1024 := by
      simp only [roleTransferBytes,Fin.val_zero,ite_true] at inside
      omega
    let row : Fin 64:=⟨element/16,by omega⟩
    let k : Fin 16:=⟨element%16,Nat.mod_lt _ (by decide)⟩
    have index : row.val*16+k.val=element := by dsimp only [row,k];omega
    obtain ⟨payload,access,size,two,made,member⟩:=writes.aWrites rfl row k
    refine ⟨payload,access,size,two,?_,?_⟩
    · simpa [inputMap,index] using made
    · simpa only [index] using member
  · have bound : element < 128 := by
      simp only [roleTransferBytes,Fin.val_one,show (1:Nat)≠0 by decide,ite_false] at inside
      omega
    let column : Fin 8:=⟨element/16,by omega⟩
    let k : Fin 16:=⟨element%16,Nat.mod_lt _ (by decide)⟩
    have index : column.val*16+k.val=element := by dsimp only [column,k];omega
    obtain ⟨payload,access,size,two,made,member⟩:=writes.bWrites rfl column k
    refine ⟨payload,access,size,two,?_,?_⟩
    · simpa [inputMap,index] using made
    · simpa only [index] using member

theorem graph_shared_write_access_constructor
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? id=some operation) (written : operation.write=some access)
    (shared : SharedWriteSpace access.footprint.space)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value) (allocation : byte.allocation=6) :
    ∃ (site : SourceCopySite) (issue element : Nat) (payload : EncodedScalar),
      site∈generationCopySiteLog p (coord p 0) p.slices inventory.log ∧
      (w.graph e).event? issue=some (site.event p (coord p 0)) ∧
      (w.graph e).asyncEffectOf issue id ∧
      2*(element+1) ≤ roleTransferBytes site.2.1 ∧
      payload.size=2 ∧ access.footprint.size=2 ∧
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId (coord p 0))
        .sharedCTA ((inputMap p site.2.1).sharedByte
          (BitVec.ofNat 64 (tileOffset (generationStage site.1) site.2.1)) element)
        payload payload.size=.ok access ∧
      (w.graph e).event? id=some
        ⟨.asynchronous ((geometry p).threadId (coord p 0)) site.2.2 0 (2*element+2),
          .memory ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,
            none,some access⟩⟩ := by
  have size:=graph_shared_access_size_two p profile initial a b pre e w complete
    id operation access found (Or.inr written) shared byte value physical allocation
  obtain ⟨site,issue,element,event,member,issueHere,effect,here,origin,budget,proxy⟩:=
    graph_shared_write_source_copy p profile initial a b pre e w complete inventory
      id operation access found written shared
  rw [size] at budget
  have inside : 2*(element+1) ≤ roleTransferBytes site.2.1 := by omega
  have matrixWrites:=source_copy_access_constructors p profile initial a b pre e w
    admitted complete snapshot inventory site member
  obtain ⟨payload,actual,two,width,made,actualMember⟩:=matrixWrites.element_access_witness element inside
  let actualEvent : Event SymbolicByte:=
    ⟨.asynchronous ((geometry p).threadId (coord p 0)) site.2.2 0 (2*element+2),
      .memory ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some actual⟩⟩
  have raw : actualEvent∈e.execution.events := (e.execution.event_mem _).mpr ⟨coord p 0,actualMember⟩
  have observed : actualEvent∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨actualId,actualHere⟩:=List.mem_iff_getElem?.mp observed
  have graphHere : (w.graph e).event? actualId=some actualEvent:=actualHere
  have sameId:=(graph_source_unique_async_origins p profile initial a b pre e complete w) id actualId event actualEvent
    ((geometry p).threadId (coord p 0)) site.2.2 0 (2*element+2) here graphHere origin rfl
  have actualMemory : (w.graph e).memory? id=some
      ⟨.gpuThread ((geometry p).threadId (coord p 0)),.store,⟨.weak,none,.async⟩,none,some actual⟩ := by
    rw [sameId]
    simp [ExecutionGraph.memory?,graphHere,actualEvent,Event.memory?]
  have sameOperation:=Option.some.inj (found.symm.trans actualMemory)
  rw [sameOperation] at written
  have sameAccess:=Option.some.inj written
  subst actual
  refine ⟨site,issue,element,payload,member,issueHere,effect,inside,width,size,made,?_⟩
  rw [sameId]
  exact graphHere

#print axioms SourceCopyAccesses.element_access_witness
#print axioms graph_shared_write_access_constructor
end HopperMatmulParam
