import Tests.Execution.ParameterBootstrap

namespace PTX.Model.Tests.ParameterExecutionDraft

theorem kernel_admitted (profile : MachineProfile) : KernelAdmitted (kernel profile) := by
  refine ⟨?_,program_admitted,?_⟩
  · simp [kernel,geometry,LaunchGeometry.structuralValidity]
  · intro t space address a b ha hb
    simp [kernel,memory,AddressModel.matchingWindows] at ha

theorem graph_sc_structure (profile : MachineProfile) : (graph profile).SCStructure := by
  refine ⟨?_,?_,?_⟩
  · intro id path
    cases path with
    | edge h=>cases h
    | tail _ h=>cases h
  · intro x y h;cases h
  · intro x y distinct first last strong
    obtain ⟨event,he,hsc⟩:=first
    have all : ∀ e∈(graph profile).events,¬e.scFence := by
      rw [actual_graph_events]
      simp [rawEvents,observerEvent,Event.scFence]
    exact False.elim (all event (List.mem_of_getElem? he) hsc)

theorem actual_cause_order_bounds (profile : MachineProfile) (byte : PhysicalByte) (x y : Nat)
    (h : witness.cause (observed profile) byte x y) :
    x<y ∧ swapThreadRank x<swapThreadRank y := by
  have noSC : ∀ a b,¬(graph profile).sc a b := by intro a b h;cases h
  have rfForward : ∀ b a r,(graph profile).rf b (.event a) r → a<r := by
    intro b a r h;cases h
  have rfRank : ∀ b a r,(graph profile).rf b (.event a) r →
      swapThreadRank a<swapThreadRank r := by
    intro b a r h;cases h
  refine ⟨?_,?_⟩
  · exact ExecutionGraph.PlainEvents.cause_forward (graph profile) (graph_plain profile)
      (graph_no_release profile) noSC (po_forward profile)
      (fun a b edge=>(completion_order_bounds profile a b edge).1) rfForward
      witness.barriers witness.mbarriers byte x y h
  · exact RankRules.cause_forward (graph profile) (graph_plain profile) swapThreadRank
      (graph_no_release profile) noSC (po_swap_rank profile)
      (fun a b edge=>(completion_order_bounds profile a b edge).2) rfRank
      witness.barriers witness.mbarriers byte x y h

theorem actual_conflicting_accesses_unordered (profile : MachineProfile) (byte : PhysicalByte) :
    ¬witness.cause (observed profile) byte 3 7 ∧
    ¬witness.cause (observed profile) byte 7 3 := by
  constructor
  · intro h
    have bad:=(actual_cause_order_bounds profile byte 3 7 h).2
    change (7:Nat)<3 at bad
    omega
  · intro h
    have bad:=(actual_cause_order_bounds profile byte 7 3 h).1
    omega

/-- Conditional assembly in the diagnostic: the final memory obligation is
not discarded. The actual mixed-size-race proof must discharge it. -/
theorem all_constraints_of_memory (profile : MachineProfile)
    (memoryLaw : (graph profile).toByteGraph.MemoryAxioms
      (graph profile).po (witness.cause (observed profile))) :
    CandidateConstraints (observed profile) witness := by
  let plain:=graph_plain profile
  refine
    { hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead (graph profile) plain)
      faultFree:=ExecutionCandidate.complete_faultFree _ (execution_complete profile)
      ownership:=graph_ownership profile
      programPoints:=graph_points profile
      asyncIdentities:=ExecutionGraph.PlainEvents.async_identities (graph profile) plain
      asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique (graph profile) plain
      readsFromEndpoints:=?_
      coherenceEndpoints:=?_
      scStructure:=graph_sc_structure profile
      proxyFenceForms:=?_
      fullBarrierArrivals:=?_
      fullBarrierReturns:=?_
      barriers:=ExecutionGraph.PlainEvents.barriers (graph profile) plain geometry witness.barriers
      mbarriers:=ExecutionGraph.PlainEvents.mbarriers (graph profile) plain
      mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization _
      bulkCompletion:=ExecutionGraph.PlainEvents.bulk_completion (graph profile) plain
      copyMBarrierCompletion:=ExecutionGraph.PlainEvents.copy_mbarrier_completion (graph profile) plain
      shuffles:=ExecutionGraph.PlainEvents.shuffles (graph profile) plain geometry witness.shuffles
      mma:=ExecutionGraph.PlainEvents.mma (graph profile) plain geometry witness.mma
      ldMatrix:=ExecutionGraph.PlainEvents.ldMatrix (graph profile) plain geometry witness.ldMatrix
      wgmma:=ExecutionGraph.PlainEvents.wgmma (graph profile) plain (execution profile)
        witness.wgmma witness.wgmmaControls (witness.cause (observed profile))
      memory:=memoryLaw}
  · intro byte source read h;cases h
  · intro byte source target h;cases h
  · intro id point fence h
    change (graph profile).proxyFence? id=some (point,fence) at h
    rw [ExecutionGraph.PlainEvents.no_proxyFence (graph profile) plain] at h
    cases h
  · intro id point use h
    change (graph profile).barrierArrival? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierArrival (graph profile) plain] at h
    cases h
  · intro id point use h
    change (graph profile).barrierReturn? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierReturn (graph profile) plain] at h
    cases h


def diagnosticRead : MemoryAccess SymbolicByte:=
  zeroAccess (thread 0) .global (encodeInteger .w64 0) (by decide)
def diagnosticWrite : MemoryAccess SymbolicByte:=
  zeroAccess (thread 1) .global (encodeInteger .w32 1) (by decide)
def diagnosticReadOp : MemoryOperation SymbolicByte:=
  ⟨.gpuThread (geometry.threadId (thread 0)),.load,attrs,some diagnosticRead,none⟩
def diagnosticWriteOp : MemoryOperation SymbolicByte:=
  ⟨.gpuThread (geometry.threadId (thread 1)),.store,attrs,none,some diagnosticWrite⟩

theorem actual_read_endpoint (profile : MachineProfile) :
    (graph profile).memory? 3=some diagnosticReadOp := by
  change (graph profile).events[3]?.bind Event.memory?=_
  rw [actual_graph_events]
  rfl

theorem actual_write_endpoint (profile : MachineProfile) :
    (graph profile).memory? 7=some diagnosticWriteOp := by
  change (graph profile).events[7]?.bind Event.memory?=_
  rw [actual_graph_events]
  rfl

theorem actual_read_byte (profile : MachineProfile) :
    (graph profile).toByteGraph.reads 3 ⟨1,0⟩ (.bits 0) := by
  refine ⟨diagnosticReadOp,actual_read_endpoint profile,diagnosticRead,rfl,
    diagnosticRead.footprint.byteAt ⟨0,by decide⟩,?_,?_⟩
  · exact diagnosticRead.atAddress_byteAt ⟨0,by decide⟩
  · rfl

theorem actual_write_byte (profile : MachineProfile) :
    (graph profile).toByteGraph.writes 7 ⟨1,0⟩ (.bits 1) := by
  refine ⟨diagnosticWriteOp,actual_write_endpoint profile,diagnosticWrite,rfl,
    diagnosticWrite.footprint.byteAt ⟨0,by decide⟩,?_,?_⟩
  · exact diagnosticWrite.atAddress_byteAt ⟨0,by decide⟩
  · rfl

theorem actual_overlap (profile : MachineProfile) :
    (graph profile).toByteGraph.virtualOverlap 3 7 := by
  refine ⟨diagnosticReadOp,diagnosticWriteOp,diagnosticRead,diagnosticWrite,
    actual_read_endpoint profile,actual_write_endpoint profile,Or.inl rfl,Or.inr rfl,
    ⟨⟨.global 0,0⟩,?_,?_⟩⟩ <;> decide

theorem actual_not_strong (profile : MachineProfile) :
    ¬(graph profile).toByteGraph.strong (graph profile).po 3 7 := by
  rintro ⟨a,b,ha,hb,hstrong⟩
  have hea : a=diagnosticReadOp:=Option.some.inj (ha.symm.trans (actual_read_endpoint profile))
  have heb : b=diagnosticWriteOp:=Option.some.inj (hb.symm.trans (actual_write_endpoint profile))
  subst a;subst b
  have h:=hstrong.2.2 diagnosticRead diagnosticWrite (Or.inl rfl) (Or.inr rfl)
  have bad : (8:Nat)=4:=h.2.2
  cases bad

theorem actual_mixed_race (profile : MachineProfile) :
    (graph profile).toByteGraph.dataRace (graph profile).po
      (witness.cause (observed profile)) 3 7 :=
  ⟨⟨1,0⟩,⟨by decide,actual_overlap profile,
      Or.inr ⟨⟨.bits 0,actual_read_byte profile⟩,⟨.bits 1,actual_write_byte profile⟩⟩⟩,
    (actual_conflicting_accesses_unordered profile ⟨1,0⟩).1,
    (actual_conflicting_accesses_unordered profile ⟨1,0⟩).2,
    actual_not_strong profile⟩

theorem actual_nonuniform (profile : MachineProfile) :
    ¬(graph profile).toByteGraph.uniformSize 3 7 := by
  intro h
  have bad : (8:Nat)=4:=(h diagnosticReadOp diagnosticWriteOp diagnosticRead diagnosticWrite
    (actual_read_endpoint profile) (actual_write_endpoint profile) (Or.inl rfl) (Or.inr rfl)).2.2
  cases bad

theorem actual_no_mixed_fails (profile : MachineProfile) :
    ¬(graph profile).toByteGraph.noMixedSizeRace (graph profile).po
      (witness.cause (observed profile)) :=
  fun h=>actual_nonuniform profile (h 3 7 (actual_mixed_race profile))

theorem actual_memory_axioms (profile : MachineProfile) :
    (graph profile).toByteGraph.MemoryAxioms (graph profile).po
      (witness.cause (observed profile)) := by
  intro h
  exact False.elim (actual_no_mixed_fails profile h)

theorem actual_consistent (profile : MachineProfile) : Consistent (observed profile) :=
  ⟨kernel_admitted profile,witness,all_constraints_of_memory profile (actual_memory_axioms profile)⟩

def diagnosticParameter : MemoryAccess SymbolicByte:=
  zeroAccess (thread 0) .param (encodeInteger .w64 0) (by decide)
def diagnosticParameterOp : MemoryOperation SymbolicByte:=
  ⟨.gpuThread (geometry.threadId (thread 0)),.load,attrs,some diagnosticParameter,none⟩

theorem actual_parameter_endpoint (profile : MachineProfile) :
    (graph profile).memory? 2=some diagnosticParameterOp := by
  change (graph profile).events[2]?.bind Event.memory?=_
  rw [actual_graph_events]
  rfl

theorem actual_parameter_byte (profile : MachineProfile) :
    (graph profile).toByteGraph.reads 2 ⟨0,0⟩ (.bits 0) := by
  refine ⟨diagnosticParameterOp,actual_parameter_endpoint profile,diagnosticParameter,rfl,
    diagnosticParameter.footprint.byteAt ⟨0,by decide⟩,?_,?_⟩
  · exact diagnosticParameter.atAddress_byteAt ⟨0,by decide⟩
  · rfl

/-- A deliberately mixed-size-racy diagnostic. This is not an Ampere kernel
counterexample, not an admissible paper application, and not a paper-unsoundness claim. -/
theorem actual_complete_consistent_parameter_diagnostic (profile : MachineProfile) :
    Consistent (observed profile) ∧ (observed profile).execution.Complete ∧
    (graph profile).toByteGraph.reads 2 ⟨0,0⟩ (.bits 0) ∧
    (graph profile).initial ⟨0,0⟩≠.bits 0 :=
  ⟨actual_consistent profile,execution_complete profile,actual_parameter_byte profile,by
    change (SymbolicByte.bits 1)≠.bits 0
    intro bad
    exact (by decide : (1 : BitVec 8)≠0) (SymbolicByte.bits.inj bad)⟩

#print axioms actual_mixed_race
#print axioms actual_memory_axioms
#print axioms actual_consistent
#print axioms actual_complete_consistent_parameter_diagnostic


set_option maxHeartbeats 1000000 in
theorem finite_write_facet_unique (profile : MachineProfile) :
    ∀ i : Fin 18,∀ operation access,
      (graph profile).memory? i.val=some operation →
      operation.write=some access → i.val=7 ∧ access=diagnosticWrite := by
  intro i operation access ho hw
  fin_cases i
  all_goals simp [ExecutionGraph.memory?,ExecutionGraph.event?,actual_graph_events,
    rawEvents,observerEvent,Event.memory?,diagnosticWrite] at ho
  all_goals cases ho
  all_goals cases hw
  all_goals exact ⟨rfl,rfl⟩

theorem write_facet_unique (profile : MachineProfile) (id : Nat)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (ho : (graph profile).memory? id=some operation) (hw : operation.write=some access) :
    id=7 ∧ access=diagnosticWrite := by
  have present : ∃ e,(graph profile).event? id=some e := by
    cases he : (graph profile).event? id with
    | none=>simp [ExecutionGraph.memory?,he] at ho
    | some e=>exact ⟨e,rfl⟩
  obtain ⟨e,he⟩:=present
  exact finite_write_facet_unique profile ⟨id,graph_index_bound profile id e he⟩ operation access ho hw

theorem actual_writes_only_global_allocation (profile : MachineProfile) (id : Nat)
    (byte : PhysicalByte) (value : SymbolicByte)
    (h : (graph profile).toByteGraph.writes id byte value) : byte.allocation=1 := by
  obtain ⟨operation,ho,access,hw,address,ha,hl⟩:=h
  obtain ⟨_,rfl⟩:=write_facet_unique profile id operation access ho hw
  have contains : diagnosticWrite.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at ha
  have hs : address.space=.global 0:=contains.1
  change layout address=some byte at hl
  by_cases bound : address.offset.toNat<8
  · have hb : some (⟨1,address.offset.toNat⟩ : PhysicalByte)=some byte := by
      simpa [layout,bound,hs] using hl
    exact congrArg PhysicalByte.allocation (Option.some.inj hb).symm
  · simp [layout,bound] at hl

theorem actual_parameter_storage_unwritten (profile : MachineProfile) :
    ∀ id value,¬(graph profile).toByteGraph.writes id ⟨0,0⟩ value := by
  intro id value h
  have bad : (0:Nat)=1:=actual_writes_only_global_allocation profile id ⟨0,0⟩ value h
  cases bad

#print axioms actual_parameter_storage_unwritten

#print axioms kernel_admitted
#print axioms graph_sc_structure
#print axioms actual_cause_order_bounds
#print axioms actual_conflicting_accesses_unordered
#print axioms all_constraints_of_memory
end PTX.Model.Tests.ParameterExecutionDraft
