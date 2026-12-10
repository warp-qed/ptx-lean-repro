import Kernels.MoEPipeline.HistoryReadSourceProof
import Kernels.MoERouting.RawWriteProof
import Kernels.MoEExperts.RawWriteProof
import Kernels.MoECombine.RawWriteProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem routing_address_facts (cfg : Config) (valid : cfg.Valid) :
    MoERouting.HistoryTrace.AddressFacts (routingParams cfg) :=
  ⟨routing_alignment cfg valid,by rw [routing_arena];exact valid.arenaValid,
    valid.routingNoWrap,routing_no_wrap cfg valid⟩

theorem experts_address_facts (cfg : Config) (valid : cfg.Valid) :
    MoEExperts.HistoryTrace.AddressFacts (expertParams cfg) :=
  ⟨valid.arenaValid,valid.expertColumnNoWrap,valid.expertGrids,valid.expertRowNoWrap,rfl⟩

theorem combine_address_facts (cfg : Config) (valid : cfg.Valid) :
    MoECombine.HistoryTrace.AddressFacts (combineParams cfg) :=
  ⟨valid.arenaValid,valid.combineColumnNoWrap,valid.combineRowNoWrap,rfl⟩

theorem history_persistent_allocation_of_resolved {launches : List SequentialStage}
    (trace : SequentialTrace launches initial final) (stage : Nat) (byte physical : PhysicalByte)
    (mapped : historyMemoryPlan.resolve trace stage byte=some physical)
    (small : byte.allocation<10) (persistent : byte.allocation≠3) :
    physical.allocation=byte.allocation := by
  obtain ⟨lifetime,binding,_⟩:=(historyMemoryPlan.resolve_spec trace stage byte physical).mp mapped
  simp only [historyMemoryPlan,ite_eq_right persistent,ite_eq_left small,Option.some.injEq] at binding
  exact binding.symm

/-- Every actual shared-graph store retains its real stage and its original
output region. The real candidate is recovered from the trace;no local
Consistent,mathematical input initialization or Oracle hypothesis appears. -/
theorem actual_history_stage_write_regions (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (physical : PhysicalByte) (value : SymbolicByte)
    (written : (historyMemoryPlan.graph trace rf co sc).toByteGraph.writes id physical value) :
    (located.stage=0 ∧ physical.allocation=2) ∨
    (located.stage=1 ∧ (physical.allocation=7 ∨ physical.allocation=8)) ∨
    (located.stage=2 ∧ physical.allocation=9) := by
  obtain ⟨byte,mapped,actual⟩:=(historyMemoryPlan.graph_writes_at_location trace rf co sc id located found physical value).mp written
  have localWritten:=(SequentialTrace.writes_at_location trace id located found byte value rf co sc).mp actual
  have snapshotFound:=trace.locate_snapshot id located found
  have snapshotMember : located.snapshot∈trace.snapshots := List.mem_iff_getElem?.mpr ⟨located.stage,snapshotFound⟩
  have localComplete:=trace.snapshot_complete located.snapshot snapshotMember complete
  obtain ⟨sourceStage,stageFound,incoming,observed,snapshotSame⟩:=
    trace.snapshot_at_stage located.stage located.snapshot snapshotFound
  let localIndex : Nat:=located.localId.val
  change (located.snapshot.observed.toGraph rf co sc).toByteGraph.writes localIndex byte value at localWritten
  rw [snapshotSame] at localWritten localComplete
  have bound:=(List.getElem?_eq_some_iff.mp stageFound).1
  have casesStage : located.stage=0 ∨ located.stage=1 ∨ located.stage=2 := by
    simp only [stages,List.length_cons,List.length_nil] at bound
    omega
  rcases casesStage with first | second | third
  · simp only [stages,first,List.getElem?_cons_zero,Option.some.injEq] at stageFound
    subst sourceStage
    have region:=MoERouting.HistoryTrace.address_write_allocation (routingParams cfg) (routing_address_facts cfg valid)
      profile ((routing cfg profile).input incoming) observed localComplete rf co sc localIndex byte value localWritten
    have same:=history_persistent_allocation_of_resolved trace located.stage byte physical mapped (by omega) (by omega)
    exact Or.inl ⟨first,same.trans region⟩
  · simp only [stages,second,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at stageFound
    subst sourceStage
    have region:=MoEExperts.HistoryTrace.address_writes_only_output (expertParams cfg) (experts_address_facts cfg valid)
      profile ((experts cfg profile).input incoming) observed localComplete rf co sc localIndex byte value localWritten
    have same:=history_persistent_allocation_of_resolved trace located.stage byte physical mapped (by omega) (by omega)
    exact Or.inr (Or.inl ⟨second,region.imp (fun h=>same.trans h) (fun h=>same.trans h)⟩)
  · simp only [stages,third,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at stageFound
    subst sourceStage
    have region:=MoECombine.HistoryTrace.address_writes_only_output (combineParams cfg) (combine_address_facts cfg valid)
      profile ((combine cfg profile).input incoming) observed localComplete rf co sc localIndex byte value localWritten
    have same:=history_persistent_allocation_of_resolved trace located.stage byte physical mapped (by omega) (by omega)
    exact Or.inr (Or.inr ⟨third,same.trans region⟩)

/-- The actual input regions,classified only for this MoE arena. This
proof-side predicate is not added to any kernel Pre or admission rule. -/
def IsReadOnlyInputByte (byte : PhysicalByte) : Prop :=
  byte.allocation=0 ∨ byte.allocation=1 ∨ byte.allocation=4 ∨ byte.allocation=5 ∨ byte.allocation=6

theorem actual_history_inputs_unwritten (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (byte : PhysicalByte) (input : IsReadOnlyInputByte byte)
    (write : Nat) (value : SymbolicByte) :
    ¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write byte value := by
  intro written
  have actualWritten:=written
  obtain ⟨operation,record,_⟩:=written
  change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? write=some operation at record
  rw [historyMemoryPlan.graph_memory] at record
  cases found : trace.locate write with
  | none=>simp [found] at record
  | some located=>
    have regions:=actual_history_stage_write_regions cfg profile valid trace complete w.rf w.co w.sc write located found byte value actualWritten
    unfold IsReadOnlyInputByte at input
    rcases regions with ⟨_,route⟩ | ⟨_,expert⟩ | ⟨_,output⟩ <;> omega

theorem actual_history_inputs_untainted (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (read : Nat) (byte : PhysicalByte) (input : IsReadOnlyInputByte byte) :
    ¬(w.graph (.stream trace historyMemoryPlan)).toByteGraph.tainted
      (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan)) read byte := by
  intro tainted
  rcases tainted with ⟨write,value,written,_⟩ | ⟨write,other,value,otherValue,written,_⟩
  · exact actual_history_inputs_unwritten cfg profile valid trace complete w byte input write value written
  · exact actual_history_inputs_unwritten cfg profile valid trace complete w byte input write value written

/-- Readonly data reads in ANY actual stage agree with the one true incoming
W0. The original guarded laws are enabled on the SAME historical witness;
no correct-oracle,untainted or local Consistent assumption is supplied. -/
theorem actual_history_readonly_input_value (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (read : Nat) (byte : PhysicalByte) (input : IsReadOnlyInputByte byte) (value : SymbolicByte)
    (reading : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.reads read byte value) :
    value=initial byte := by
  have laws:=actual_history_enabled_memory_laws cfg profile valid trace complete w checks
  have actual:=ByteGraph.observer_value_of_no_write (w.graph (.stream trace historyMemoryPlan)).toByteGraph
    (w.graph (.stream trace historyMemoryPlan)).po (w.cause (.stream trace historyMemoryPlan))
    laws.sources laws.values read byte value reading
    (actual_history_inputs_untainted cfg profile valid trace complete w read byte input)
    (actual_history_inputs_unwritten cfg profile valid trace complete w byte input)
  have small : byte.allocation<10 := by unfold IsReadOnlyInputByte at input;omega
  have persistent : byte.allocation≠3 := by unfold IsReadOnlyInputByte at input;omega
  have origin : historyMemoryPlan.initialByte? trace byte=some (initial byte) := by
    cases byte with
    | mk allocation offset=>
      simp [SequentialMemoryPlan.initialByte?,historyMemoryPlan,small,persistent,bind,Option.bind]
  exact actual.trans (historyMemoryPlan.initialImage_of_resolved_origin trace byte (initial byte) origin)

#print axioms actual_history_stage_write_regions
#print axioms actual_history_inputs_unwritten
#print axioms actual_history_inputs_untainted
#print axioms actual_history_readonly_input_value
end MoEPipeline
