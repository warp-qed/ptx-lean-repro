import Kernels.MoEPipeline.HistoryResourceAdmissionProof
import Common.Proof.Composition.SequentialMemoryGraphRules
import Common.Proof.Execution.Memory.ScalarMemoryGraphRules

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}

/-- The actual three PTX bodies have only scalar instructions and the
already implemented parameter/global32 load/store profile. A proof profile
classifies real execution;it is not a new admission predicate. -/
theorem actual_snapshot_data_profile (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (snapshot : SequentialSnapshot) (snapshotMember : snapshot∈trace.snapshots) :
    snapshot.kernel.program.all (fun instruction=>ScalarMemoryRegime.dataProfile instruction.opcode)=true := by
  obtain ⟨stage,member,program,_,_⟩:=trace.snapshot_stage_data snapshot snapshotMember
  rw [program]
  simp only [stages,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · change MoERouting.program.all (fun instruction=>ScalarMemoryRegime.dataProfile instruction.opcode)=true
    decide
  · change MoEExperts.program.all (fun instruction=>ScalarMemoryRegime.dataProfile instruction.opcode)=true
    decide
  · change MoECombine.program.all (fun instruction=>ScalarMemoryRegime.dataProfile instruction.opcode)=true
    decide

/-- Reuse the existing scalar event proof framework with the actual arena
and entry layout. These layout facts are derived,not caller assumptions. -/
noncomputable def actual_history_graph_context (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (snapshot : SequentialSnapshot) (member : snapshot∈trace.snapshots) :
    ScalarMemoryRegime.GraphContext snapshot.kernel where
  accepted:=actual_snapshot_data_profile cfg profile trace snapshot member
  parameterByte:=fun byte=>byte.allocation=3
  parameterImage:=by
    intro access space byte value physical
    obtain ⟨address,readValue,layout⟩:=physical
    have contains : access.footprint.contains address := by
      by_contra absent
      simp [MemoryAccess.atAddress,absent] at readValue
    have sameSpace:=contains.1.trans space
    apply actual_snapshot_parameter_allocation cfg profile trace snapshot member byte
    rcases address with ⟨actualSpace,offset⟩
    change actualSpace=_ at sameSpace
    subst actualSpace
    exact ⟨offset,layout⟩
  globalImage:=by
    intro address byte space layout
    rcases address with ⟨actualSpace,offset⟩
    change actualSpace=_ at space
    subst actualSpace
    rw [actual_snapshot_global_layout cfg profile trace snapshot member] at layout
    exact cfg.arena.global_not_parameter snapshot.kernel.geometry.launch.device offset byte layout

/-- Memory records in the actual shared history retain the scalar run
invariant or the exact actual Observer event. Arbitrary Oracle answers and
faulted finite prefixes are included;no local Consistent or Pre is assumed. -/
theorem actual_located_memory_regime (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (operation : MemoryOperation SymbolicByte) (record : located.event.memory?=some operation) :
    (operation.wellFormed ∧ ScalarMemoryRegime.MemoryRegime located.snapshot.kernel operation ∧
      ∃ (thread : ThreadCoord located.snapshot.kernel.geometry) (point : ProgramPoint),
        located.event.origin=.program point ∧ point.thread=located.snapshot.kernel.geometry.threadId thread ∧
        point.instruction<ScalarMemoryRegime.retiredClock (located.snapshot.observed.execution.finalState thread) ∧
        located.event∈located.snapshot.observed.execution.threadEvents thread) ∨
    (∃ site∈located.snapshot.observed.domain.sites,
      located.event=observerEvent located.snapshot.launch site (located.snapshot.observed.observed site.physical) ∧
      operation=⟨.observer located.snapshot.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>located.snapshot.observed.observed site.physical⟩,none⟩) := by
  have member : located.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨located.stage,trace.locate_snapshot id located found⟩
  let context:=actual_history_graph_context cfg profile trace located.snapshot member
  have localFound : (located.snapshot.observed.toGraph rf co sc).event? located.localId.val=some located.event := by
    change located.snapshot.events[located.localId.val]?=some located.snapshot.events[located.localId.val]
    exact List.getElem?_eq_getElem located.localId.isLt
  have localRecord : (located.snapshot.observed.toGraph rf co sc).memory? located.localId.val=some operation := by
    rw [ExecutionGraph.memory?,localFound]
    exact record
  rcases ScalarMemoryRegime.graph_memory_cases located.snapshot.kernel context located.snapshot.observed
      rf co sc located.localId.val operation localRecord with
      ⟨thread,event,threadMember,eventFound,memory⟩ | ⟨site,siteMember,kind,eventFound⟩
  · have eventSame : located.event=event := Option.some.inj (localFound.symm.trans eventFound)
    obtain ⟨well,regime,point,origin,owner,before⟩:=ScalarMemoryRegime.raw_memory_facts
      located.snapshot.kernel context located.snapshot.observed thread event operation threadMember memory
    exact Or.inl ⟨well,regime,thread,point,by rw [eventSame];exact origin,owner,before,by rw [eventSame];exact threadMember⟩
  · exact Or.inr ⟨site,siteMember,Option.some.inj (localFound.symm.trans eventFound),kind⟩

/-- All actual scalar data/Observer records use the generic proxy;this is a
proved property of the real code,not a general stream/proxy assumption. -/
theorem actual_history_memory_proxy_generic (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (record : (historyMemoryPlan.graph trace rf co sc).memory? id=some operation) :
    operation.attributes.proxy=.generic := by
  rw [historyMemoryPlan.graph_memory] at record
  cases found : trace.locate id with
  | none=>simp [found] at record
  | some located=>
    simp only [found,Option.bind_some] at record
    rcases actual_located_memory_regime cfg profile trace rf co sc id located found operation record with
        ⟨_,regime,_⟩ | ⟨site,_,_,rfl⟩
    · exact regime.1
    · rfl

/-- Every actual shared-graph store is an aligned four-byte global access.
This remains true before global memory laws are enabled. -/
theorem actual_history_write_shape (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (record : (historyMemoryPlan.graph trace rf co sc).memory? id=some operation)
    (writing : operation.write=some access) :
    access.footprint.space=.global cfg.arena.device ∧ access.footprint.size=4 ∧
      access.footprint.base.toNat%4=0 := by
  rw [historyMemoryPlan.graph_memory] at record
  cases found : trace.locate id with
  | none=>simp [found] at record
  | some located=>
    simp only [found,Option.bind_some] at record
    rcases actual_located_memory_regime cfg profile trace rf co sc id located found operation record with
        ⟨_,⟨_,parameter | global⟩,_⟩ | ⟨site,_,_,rfl⟩
    · rw [parameter.2.1] at writing;cases writing
    · have shape:=global access (Or.inr writing)
      rw [actual_history_device cfg profile trace id located found] at shape
      exact shape
    · cases writing

/-- Every actual store targets a persistent arena identity. Launch-private
parameter births can never become a real writer source in the common graph. -/
theorem actual_history_write_allocation_lt_ten (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (physical : PhysicalByte) (value : SymbolicByte)
    (written : (historyMemoryPlan.graph trace rf co sc).toByteGraph.writes id physical value) :
    physical.allocation<10 := by
  have actualWritten:=written
  obtain ⟨operation,record,_⟩:=written
  change (historyMemoryPlan.graph trace rf co sc).memory? id=some operation at record
  rw [historyMemoryPlan.graph_memory] at record
  cases found : trace.locate id with
  | none=>simp [found] at record
  | some located=>
    obtain ⟨byte,mapped,source,sourceOperation,lookup,memory,localWritten⟩:=
      (historyMemoryPlan.graph_writes_at_location trace rf co sc id located found physical value).mp actualWritten
    have sourceSame : located=source := Option.some.inj (found.symm.trans lookup)
    subst source
    obtain ⟨access,writing,address,valueAt,layout⟩:=localWritten
    have actualRecord : (historyMemoryPlan.graph trace rf co sc).memory? id=some sourceOperation := by
      rw [historyMemoryPlan.graph_memory,found]
      exact memory
    have shape:=actual_history_write_shape cfg profile trace rf co sc id sourceOperation access actualRecord writing
    have contains : access.footprint.contains address := by
      by_contra absent
      simp [MemoryAccess.atAddress,absent] at valueAt
    have space : address.space=.global cfg.arena.device := contains.1.trans shape.1
    have notParameter : byte.allocation≠3 := by
      rcases actual_history_address cfg profile trace id located found address byte layout with
          ⟨parameter,_⟩ | ⟨_,persistent⟩
      · have impossible:=parameter.symm.trans space
        cases impossible
      · exact persistent
    have storage:=actual_history_storage cfg profile trace id located found address byte layout
    have normal : historyMemoryPlan.resolve trace located.stage byte=some byte := by
      simpa only [ite_eq_right notParameter] using actual_storage_resolve_eq trace id located found byte storage
    have same : physical=byte := Option.some.inj (mapped.symm.trans normal)
    rw [same]
    exact history_storage_allocation_bound byte storage

theorem actual_history_private_allocation_unwritten (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) (privateByte : 10 ≤ byte.allocation) :
    ¬(historyMemoryPlan.graph trace rf co sc).toByteGraph.writes id byte value := by
  intro written
  have bound:=actual_history_write_allocation_lt_ten cfg profile trace rf co sc id byte value written
  omega

/-- Any represented read through an actual entry-parameter footprint stays
inside this stage's private normalized resource. The current direct-entry
implementation may emit no such load;the conclusion also excludes a future
parameter alias from being treated as a persistent global writer source. -/
theorem actual_history_parameter_read_private (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (record : (historyMemoryPlan.graph trace rf co sc).memory? id=some operation)
    (selected : operation.read=some access)
    (space : access.footprint.space=.kernelParam located.snapshot.launch.device located.snapshot.launch.grid)
    (physical : PhysicalByte) (value : SymbolicByte)
    (read : (historyMemoryPlan.graph trace rf co sc).toByteGraph.reads id physical value) :
    10 ≤ physical.allocation := by
  obtain ⟨byte,mapped,source,sourceOperation,lookup,memory,readAccess,readSelected,physicalRead⟩:=
    (historyMemoryPlan.graph_reads_at_location trace rf co sc id located found physical value).mp read
  have sameSource : located=source := Option.some.inj (found.symm.trans lookup)
  subst source
  have originalRecord : located.event.memory?=some operation := by
    simpa only [historyMemoryPlan.graph_memory,found,Option.bind_some] using record
  have sameOperation : sourceOperation=operation := Option.some.inj (memory.symm.trans originalRecord)
  subst sourceOperation
  have sameAccess : readAccess=access := Option.some.inj (readSelected.symm.trans selected)
  subst readAccess
  have snapshotMember : located.snapshot∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨located.stage,trace.locate_snapshot id located found⟩
  have parameter := (actual_history_graph_context cfg profile trace located.snapshot snapshotMember).parameterImage
    access space byte value physicalRead
  change byte.allocation=3 at parameter
  have normal : historyMemoryPlan.resolve trace located.stage byte=some ⟨10+located.stage,byte.offset⟩ := by
    simpa only [ite_eq_left parameter] using actual_storage_resolve_eq trace id located found byte (Or.inr parameter)
  have same : physical=⟨10+located.stage,byte.offset⟩ := Option.some.inj (mapped.symm.trans normal)
  rw [same]
  change 10 ≤ 10+located.stage
  omega

/-- A parameter operation cannot race any shared-history event,regardless
of which relations are later selected:its private read bytes have no writer. -/
theorem actual_history_parameter_operation_no_race (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (record : (historyMemoryPlan.graph trace rf co sc).memory? id=some operation)
    (readonly : operation.write=none) (selected : operation.read=some access)
    (space : access.footprint.space=.kernelParam located.snapshot.launch.device located.snapshot.launch.grid) :
    ∀ other,¬(historyMemoryPlan.graph trace rf co sc).toByteGraph.dataRace
      (historyMemoryPlan.graph trace rf co sc).po cause id other ∧
      ¬(historyMemoryPlan.graph trace rf co sc).toByteGraph.dataRace
        (historyMemoryPlan.graph trace rf co sc).po cause other id := by
  apply ByteGraph.readonly_no_race_of_unwritten_reads
  · intro byte value written
    obtain ⟨otherOperation,otherRecord,otherAccess,writing,_⟩:=written
    have same : otherOperation=operation := Option.some.inj (otherRecord.symm.trans record)
    subst otherOperation
    rw [readonly] at writing
    cases writing
  · intro byte value read write written actualWrite
    exact actual_history_private_allocation_unwritten cfg profile trace rf co sc write byte written
      (actual_history_parameter_read_private cfg profile trace rf co sc id located found operation access
        record selected space byte value read) actualWrite

#print axioms actual_history_parameter_read_private
#print axioms actual_history_parameter_operation_no_race
#print axioms actual_history_write_allocation_lt_ten
#print axioms actual_history_private_allocation_unwritten
#print axioms actual_snapshot_data_profile
#print axioms actual_history_graph_context
#print axioms actual_located_memory_regime
#print axioms actual_history_memory_proxy_generic
#print axioms actual_history_write_shape
end MoEPipeline
