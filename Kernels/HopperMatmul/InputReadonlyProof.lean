import Kernels.HopperMatmul.OutputStoreLayoutProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem RawExecutionSnapshot.global_write_allocation {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited)
    (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (output : snapshot.entry.output=p.c)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈snapshot.output.final.events)
    (eventMemory : event.memory?=some operation) (write : operation.write=some access)
    (global : ∃ device,access.footprint.space=.global device)
    (byte : PhysicalByte) (value : SymbolicByte)
    (written : access.atPhysical (memory p).layout byte value) : byte.allocation=2 := by
  obtain ⟨element,made,_⟩:=snapshot.global_write_source complete event operation access member eventMemory write global
  rw [output] at made
  obtain ⟨i,layout,payload⟩:=(access.atPhysical_iff_index (memory p).layout byte value).mp written
  obtain ⟨offset,bound,expected⟩:=actual_output_store_byte_layout p initial a b pre thread element
    (snapshot.values element) access made i
  have equal:=Option.some.inj (layout.symm.trans expected)
  exact congrArg PhysicalByte.allocation equal

theorem shared_write_allocation (p : Params) (access : MemoryAccess SymbolicByte)
    (owner : CTAId) (space : access.footprint.space=.shared owner)
    (byte : PhysicalByte) (value : SymbolicByte)
    (written : access.atPhysical (memory p).layout byte value) : byte.allocation=6 := by
  obtain ⟨address,atAddress,layout⟩:=written
  have contains : access.footprint.contains address:=by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at atAddress
  have addressSpace:=contains.1.trans space
  simp only [memory,addressSpace] at layout
  split at layout
  · cases layout
    rfl
  · cases layout

/-- With the same graph's explicitly enabled laws, original ABI recovery
locates every actual write in C or shared storage. No descriptor or input
value is assumed, and no global noMixed guard is asserted here. -/
theorem graph_write_allocation_of_enabled_laws (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph e).toByteGraph.writes id byte value) :
    byte.allocation=2 ∨ byte.allocation=6 := by
  obtain ⟨operation,found,access,write,address,atAddress,layout⟩:=written
  have atPhysical : access.atPhysical (memory p).layout byte value:=⟨address,atAddress,layout⟩
  rcases graph_memory_cases p profile initial e w id operation found with
    ⟨thread,event,inThread,eventHere,memoryHere⟩ | ⟨site,inDomain,rfl,eventHere⟩
  · have spaces:=complete_thread_write_spaces p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread) event operation access inThread memoryHere write
    cases space : access.footprint.space <;> simp only [space,WritableSpace] at spaces
    case global device=>
      obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread (e.execution.oracle thread)
        (e.execution.steps thread) (complete thread)
      have recovered:=entry_parameters_of_enabled_witness p profile initial a b pre e admission
        complete w laws thread snapshot.entry
      have member : event∈snapshot.output.final.events:=by
        change event∈(runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)).events at inThread
        simpa only [snapshot.completedRun] using inThread
      exact Or.inl (snapshot.global_write_allocation (complete thread) initial a b pre recovered.2.2.1
        event operation access member memoryHere write ⟨device,space⟩ byte value atPhysical)
    case shared owner=>
      exact Or.inr (shared_write_allocation p access owner space byte value atPhysical)
  · cases write

/-- Inputs A/B, descriptors MapA/MapB and ABI storage remain unwritten
under the explicit enabled-law boundary. -/
theorem input_unwritten_of_enabled_laws (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (byte : PhysicalByte) (notOutput : byte.allocation≠2) (notShared : byte.allocation≠6)
    (id : Nat) (value : SymbolicByte) :
    ¬(w.graph e).toByteGraph.writes id byte value := by
  intro written
  rcases graph_write_allocation_of_enabled_laws p profile initial a b pre e admission complete w laws
    id byte value written with output | shared
  · exact notOutput output
  · exact notShared shared

theorem input_untainted_of_enabled_laws (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (byte : PhysicalByte) (notOutput : byte.allocation≠2) (notShared : byte.allocation≠6)
    (id : Nat) : ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) id byte := by
  rintro (⟨write,value,written,_,_⟩ | ⟨write,other,value,otherValue,written,_,_,_⟩)
  · exact input_unwritten_of_enabled_laws p profile initial a b pre e admission complete w laws
      byte notOutput notShared write value written
  · exact input_unwritten_of_enabled_laws p profile initial a b pre e admission complete w laws
      byte notOutput notShared write value written

#print axioms RawExecutionSnapshot.global_write_allocation
#print axioms shared_write_allocation
#print axioms graph_write_allocation_of_enabled_laws
#print axioms input_unwritten_of_enabled_laws
#print axioms input_untainted_of_enabled_laws
end HopperMatmul
