import Kernels.AmpereTiledMatmul.NativeWitnessExecutionFrameProof
import Kernels.AmpereTiledMatmul.WitnessAbsentProtocolProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A full actual enlarged observation domain and explicit candidate byte
choice. No observation is removed and no consistency is asserted here. -/
noncomputable def observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (domain : GlobalObservationDomain larger.layout)
    (bytes : PhysicalByte → SymbolicByte) : ObservedExecution (extendedKernel p profile initial larger) :=
  ⟨execution p profile initial a b pre larger,domain,bytes⟩

theorem observed_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte) :
    (observed p profile initial a b pre larger domain bytes).execution.Complete :=
  complete p profile initial a b pre larger extension

/-- Arbitrary additional global representatives and byte choices preserve
the actual source event forms. Values still require a separate memory proof. -/
theorem observed_source_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte) :
    SourceEvents (observed p profile initial a b pre larger domain bytes).events := by
  let e:=observed p profile initial a b pre larger domain bytes
  have native : SourceEvents e.execution.events:=by
    change SourceEvents (execution p profile initial a b pre larger).events
    rw [program_events_eq p profile initial a b pre larger extension]
    intro event member
    obtain ⟨thread,inThread⟩:=((Witness.execution p profile initial a b pre).event_mem event).mp member
    exact execution_thread_source_events p profile initial a b pre thread event inThread
  have head : SourceEvents [⟨.boundary p.launch,.boundary .kernelStart⟩]:=by
    simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease]
  have tail : SourceEvents [⟨.boundary p.launch,.boundary .kernelEnd⟩]:=by
    simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease]
  have observers : SourceEvents e.observerEvents:=by
    intro event member
    obtain ⟨site,_,rfl⟩:=List.mem_map.mp member
    simp [observerEvent,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease,
      EventOrigin.participant]
  change SourceEvents ([⟨.boundary p.launch,.boundary .kernelStart⟩]++e.execution.events++
    [⟨.boundary p.launch,.boundary .kernelEnd⟩]++e.observerEvents)
  exact (source_events_append _ _).mpr
    ⟨(source_events_append _ _).mpr ⟨(source_events_append _ _).mpr ⟨head,native⟩,tail⟩,observers⟩

theorem observed_graph_forms (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    SourceGraphForms ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc) := by
  intro id event found
  exact observed_source_events p profile initial a b pre larger extension domain bytes event
    (List.mem_iff_getElem?.mpr ⟨id,found⟩)

theorem observed_ownership (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).eventOwnership := by
  intro id event found
  exact (observed_graph_forms p profile initial a b pre larger extension domain bytes rf co sc id event found).1

#print axioms observed_complete
#print axioms observed_source_events
#print axioms observed_graph_forms
#print axioms observed_ownership
end AmpereTiledMatmul.NativeWitness
