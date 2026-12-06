import Kernels.HopperMatmulParam.GlobalStoreObserverOrderingProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem global_layout_not_shared (p : Params) (initial : InitialMemory)
    (address : ByteAddress) (device : Nat) (space : address.space=.global device)
    (byte : PhysicalByte) (layout : (memory p initial).layout address=some byte) : byte.allocation≠6:=by
  simp only [memory,space] at layout
  repeat' split at layout
  all_goals cases layout <;> simp

/-- A write to physical C is necessarily a real global output store.
The prefix cannot write C, irrespective of any memory-law guard. -/
theorem graph_write_to_C_is_global (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (actual : (w.graph e).memory? id=some operation)
    (written : operation.write=some access) (byte : PhysicalByte) (value : SymbolicByte)
    (output : byte.allocation=2) (physical : access.atPhysical (memory p initial).layout byte value) :
    access.footprint.space=.global p.launch.device:=by
  rcases graph_operation_regime p profile initial a b pre e complete w id operation actual with
    ⟨well,regime⟩ | ⟨site,inDomain,rfl,eventHere⟩
  · rcases regime with prefixAccess | ⟨readonly,store,write,space,size,aligned⟩
    · rcases prefixAccess access (Or.inr written) with ⟨⟨owner,space⟩,size,aligned⟩ | input
      · have shared:=shared_write_allocation p initial access owner space byte value physical
        omega
      · exact False.elim ((input byte value physical).1 output)
    · have equal:=Option.some.inj (written.symm.trans write)
      subst store
      exact space
  · cases written

/-- The observer's byte accesses cannot create a mixed-width race with the
program: real stores precede the API observation. This is used only to
discharge the existing global memory-law applicability guard. -/
theorem observer_operation_no_race (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (site : GlobalObservationSite) (inDomain : site∈e.domain.sites)
    (eventHere : (w.graph e).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) :
    ∀ other,¬(w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) id other ∧
      ¬(w.graph e).toByteGraph.dataRace (w.graph e).po (w.cause e) other id:=by
  have memoryHere : (w.graph e).memory? id=some
      ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩:=by
    simp [ExecutionGraph.memory?,eventHere,observerEvent,Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte value written
    obtain ⟨operation,actual,access,write,_⟩:=written
    have equal:=Option.some.inj (actual.symm.trans memoryHere)
    subst operation
    cases write
  · intro byte readValue reading write writtenValue written
    obtain ⟨operation,actual,access,read,physical⟩:=reading
    have equal:=Option.some.inj (actual.symm.trans memoryHere)
    subst operation
    cases read
    have same:=observer_access_physical_unique (memory p initial).layout site (e.observed site.physical)
      byte readValue (e.domain.resolved site inDomain) physical
    rw [same.1] at written ⊢
    have allocation:=graph_write_allocation_of_original_pre p profile initial a b pre e
      (kernel_admitted p profile initial) complete w write site.physical writtenValue written
    obtain ⟨device,siteGlobal⟩:=e.domain.global site inDomain
    have notShared:=global_layout_not_shared p initial site.address device siteGlobal site.physical
      (e.domain.resolved site inDomain)
    have output : site.physical.allocation=2:=by rcases allocation with output | shared;exact output;exact False.elim (notShared shared)
    obtain ⟨writeOperation,writeHere,writeAccess,writeSelected,physicalWrite⟩:=written
    have writePhysical : writeAccess.atPhysical (memory p initial).layout site.physical writtenValue:=physicalWrite
    have global:=graph_write_to_C_is_global p profile initial a b pre e complete w write writeOperation
      writeAccess writeHere writeSelected site.physical writtenValue output writePhysical
    exact global_store_cause_to_observer p profile initial a b pre e complete w write id
      writeOperation writeAccess writeHere writeSelected global site inDomain eventHere writtenValue writePhysical

#print axioms global_layout_not_shared
#print axioms graph_write_to_C_is_global
#print axioms observer_operation_no_race
end HopperMatmulParam
