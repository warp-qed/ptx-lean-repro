import Common.Proof.Composition.SequentialProgramPointRules
import Kernels.MoERouting.StoreUniquenessProof
import Kernels.MoEExperts.StoreUniquenessProof
import Kernels.MoECombine.StoreUniquenessProof
import Kernels.MoEPipeline.HistoryWriteRegionsProof
import Kernels.MoEPipeline.ArenaAddressProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false

/-- Different actual stages write disjoint output regions. Any two stores
to the same physical byte must therefore belong to the same real stage,
without assuming local/global Consistent or an expected data value. -/
theorem actual_history_writers_same_stage (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (first last : Nat) (left right : SequentialLocatedEvent)
    (leftFound : trace.locate first=some left) (rightFound : trace.locate last=some right)
    (byte : PhysicalByte) (firstValue lastValue : SymbolicByte)
    (firstWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes first byte firstValue)
    (lastWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes last byte lastValue) :
    left.stage=right.stage := by
  have a:=actual_history_stage_write_regions cfg profile valid trace complete w.rf w.co w.sc
    first left leftFound byte firstValue firstWrite
  have b:=actual_history_stage_write_regions cfg profile valid trace complete w.rf w.co w.sc
    last right rightFound byte lastValue lastWrite
  rcases a with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases b with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega

/-- Restricted to actual MoE global addresses,the per-event realization
retains the arena's unique virtual origin. General PTX address aliases are
still represented by the public model and are not restricted here. -/
theorem actual_history_global_layoutAt_injective (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (left right : ByteAddress) (physical : PhysicalByte)
    (leftSpace : left.space=.global cfg.arena.device) (rightSpace : right.space=.global cfg.arena.device)
    (mappedLeft : (historyMemoryPlan.graph trace rf co sc).layoutAt id left=some physical)
    (mappedRight : (historyMemoryPlan.graph trace rf co sc).layoutAt id right=some physical) :
    left=right := by
  have native (address : ByteAddress) (space : address.space=.global cfg.arena.device) :
      located.layout address=cfg.arena.globalLayout address := by
    rcases address with ⟨actualSpace,offset⟩
    change actualSpace=.global cfg.arena.device at space
    subst actualSpace
    exact actual_history_global_layout cfg profile trace id located found cfg.arena.device offset
  rw [historyMemoryPlan.graph_layoutAt trace rf co sc id located found] at mappedLeft mappedRight
  simp only [SequentialMemoryPlan.layout] at mappedLeft mappedRight
  cases first : located.layout left with
  | none=>simp [first] at mappedLeft
  | some leftByte=>
    simp only [first,Option.bind_some] at mappedLeft
    cases last : located.layout right with
    | none=>simp [last] at mappedRight
    | some rightByte=>
      simp only [last,Option.bind_some] at mappedRight
      have same:=historyMemoryPlan.resolve_injective history_plan_noncollapsing trace located.stage
        leftByte rightByte physical mappedLeft mappedRight
      subst rightByte
      exact cfg.arena.global_layout_injective left right leftByte
        ((native left leftSpace).symm.trans first) ((native right rightSpace).symm.trans last)

/-- A single actual store has one payload for a physical byte. This is
proved from its actual access and arena realization,not ValueAgreement,
expected outputs,or a single-writer assumption. -/
theorem actual_history_write_payload_unique (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (leftWrite : (historyMemoryPlan.graph trace rf co sc).toByteGraph.writes id byte leftValue)
    (rightWrite : (historyMemoryPlan.graph trace rf co sc).toByteGraph.writes id byte rightValue) :
    leftValue=rightValue := by
  obtain ⟨leftOperation,leftRecord,leftAccess,leftSelected,leftAddress,leftAt,leftLayout⟩:=leftWrite
  obtain ⟨rightOperation,rightRecord,rightAccess,rightSelected,rightAddress,rightAt,rightLayout⟩:=rightWrite
  change (historyMemoryPlan.graph trace rf co sc).memory? id=some leftOperation at leftRecord
  change (historyMemoryPlan.graph trace rf co sc).memory? id=some rightOperation at rightRecord
  have sameOperation : leftOperation=rightOperation := Option.some.inj (leftRecord.symm.trans rightRecord)
  subst rightOperation
  have sameAccess : leftAccess=rightAccess := Option.some.inj (leftSelected.symm.trans rightSelected)
  subst rightAccess
  have shape:=actual_history_write_shape cfg profile trace rf co sc id leftOperation leftAccess leftRecord leftSelected
  have leftContains : leftAccess.footprint.contains leftAddress := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at leftAt
  have rightContains : leftAccess.footprint.contains rightAddress := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at rightAt
  have actualRecord:=leftRecord
  rw [historyMemoryPlan.graph_memory] at actualRecord
  cases found : trace.locate id with
  | none=>simp [found] at actualRecord
  | some located=>
    have sameAddress:=actual_history_global_layoutAt_injective cfg profile trace rf co sc id located found
      leftAddress rightAddress byte (leftContains.1.trans shape.1) (rightContains.1.trans shape.1) leftLayout rightLayout
    rw [sameAddress] at leftAt
    exact Option.some.inj (leftAt.symm.trans rightAt)

/-- The SAME shared witness identifies at most one real store per physical
byte. Only its unconditional program-point identity field is projected;
no local Consistent predicate or mathematical data Pre is assumed. -/
theorem actual_history_store_event_unique_of_program_points (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (points : (w.graph (.stream trace historyMemoryPlan)).uniqueProgramPoints)
    (first last : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (leftWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes first byte leftValue)
    (rightWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes last byte rightValue) :
    first=last := by
  have located_write (id : Nat) (value : SymbolicByte)
      (written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes id byte value) :
      ∃ located,trace.locate id=some located := by
    obtain ⟨operation,record,_⟩:=written
    change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? id=some operation at record
    rw [historyMemoryPlan.graph_memory] at record
    cases found : trace.locate id with
    | none=>simp [found] at record
    | some located=>exact ⟨located,rfl⟩
  obtain ⟨left,leftFound⟩:=located_write first leftValue leftWrite
  obtain ⟨right,rightFound⟩:=located_write last rightValue rightWrite
  have stageSame:=actual_history_writers_same_stage cfg profile valid trace complete w first last
    left right leftFound rightFound byte leftValue rightValue leftWrite rightWrite
  have leftSnapshot:=trace.locate_snapshot first left leftFound
  have rightSnapshot:=trace.locate_snapshot last right rightFound
  rw [← stageSame] at rightSnapshot
  have snapshotSame : right.snapshot=left.snapshot := Option.some.inj (rightSnapshot.symm.trans leftSnapshot)
  obtain ⟨leftByte,leftMapped,leftActual⟩:=
    (historyMemoryPlan.graph_writes_at_location trace w.rf w.co w.sc first left leftFound byte leftValue).mp leftWrite
  obtain ⟨rightByte,rightMapped,rightActual⟩:=
    (historyMemoryPlan.graph_writes_at_location trace w.rf w.co w.sc last right rightFound byte rightValue).mp rightWrite
  rw [← stageSame] at rightMapped
  have byteSame:=historyMemoryPlan.resolve_injective history_plan_noncollapsing trace left.stage
    leftByte rightByte byte leftMapped rightMapped
  subst rightByte
  have leftLocal:=(SequentialTrace.writes_at_location trace first left leftFound leftByte leftValue w.rf w.co w.sc).mp leftActual
  have rightLocal:=(SequentialTrace.writes_at_location trace last right rightFound leftByte rightValue w.rf w.co w.sc).mp rightActual
  let leftIndex : Nat:=left.localId.val
  let rightIndex : Nat:=right.localId.val
  change (left.snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.writes leftIndex leftByte leftValue at leftLocal
  change (right.snapshot.observed.toGraph w.rf w.co w.sc).toByteGraph.writes rightIndex leftByte rightValue at rightLocal
  rw [snapshotSame] at rightLocal
  have localPoints:=historyMemoryPlan.graph_program_points_at_snapshot trace w.rf w.co w.sc
    left.stage left.snapshot leftSnapshot points
  have member : left.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨left.stage,leftSnapshot⟩
  have localComplete:=trace.snapshot_complete left.snapshot member complete
  obtain ⟨sourceStage,stageFound,incoming,observed,sourceSame⟩:=
    trace.snapshot_at_stage left.stage left.snapshot leftSnapshot
  rw [sourceSame] at leftLocal rightLocal localPoints localComplete
  have bound:=(List.getElem?_eq_some_iff.mp stageFound).1
  have casesStage : left.stage=0 ∨ left.stage=1 ∨ left.stage=2 := by
    simp only [stages,List.length_cons,List.length_nil] at bound
    omega
  have sameIndex : leftIndex=rightIndex := by
    rcases casesStage with routingStage | expertsStage | combineStage
    · simp only [stages,routingStage,List.getElem?_cons_zero,Option.some.injEq] at stageFound
      subst sourceStage
      exact MoERouting.HistoryTrace.address_store_event_unique (routingParams cfg) (routing_address_facts cfg valid)
        profile ((routing cfg profile).input incoming) observed localComplete w.rf w.co w.sc localPoints
        leftIndex rightIndex leftByte leftValue rightValue leftLocal rightLocal
    · simp only [stages,expertsStage,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at stageFound
      subst sourceStage
      exact MoEExperts.HistoryTrace.address_store_event_unique (expertParams cfg) (experts_address_facts cfg valid)
        valid.expertBlock profile ((experts cfg profile).input incoming) observed localComplete w.rf w.co w.sc localPoints
        leftIndex rightIndex leftByte leftValue rightValue leftLocal rightLocal
    · simp only [stages,combineStage,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at stageFound
      subst sourceStage
      exact MoECombine.HistoryTrace.address_store_event_unique (combineParams cfg) (combine_address_facts cfg valid)
        valid.combineGrids valid.combineBlock profile ((combine cfg profile).input incoming) observed localComplete
        w.rf w.co w.sc localPoints leftIndex rightIndex leftByte leftValue rightValue leftLocal rightLocal
  have leftId:=trace.locate_eventIndex first left leftFound
  have rightId:=trace.locate_eventIndex last right rightFound
  change trace.offset left.stage+leftIndex=first at leftId
  change trace.offset right.stage+rightIndex=last at rightId
  rw [← stageSame,← sameIndex] at rightId
  exact leftId.symm.trans rightId

theorem actual_history_store_event_unique (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (first last : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (leftWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes first byte leftValue)
    (rightWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes last byte rightValue) :
    first=last := by
  exact actual_history_store_event_unique_of_program_points cfg profile valid trace complete w checks.programPoints
    first last byte leftValue rightValue leftWrite rightWrite

theorem actual_history_store_unique (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (first last : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (leftWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes first byte leftValue)
    (rightWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes last byte rightValue) :
    first=last ∧ leftValue=rightValue := by
  have same:=actual_history_store_event_unique cfg profile valid trace complete w checks
    first last byte leftValue rightValue leftWrite rightWrite
  subst last
  exact ⟨rfl,actual_history_write_payload_unique cfg profile trace w.rf w.co w.sc
    first byte leftValue rightValue leftWrite rightWrite⟩

theorem actual_history_store_unique_of_program_points (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (points : (w.graph (.stream trace historyMemoryPlan)).uniqueProgramPoints)
    (first last : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (leftWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes first byte leftValue)
    (rightWrite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes last byte rightValue) :
    first=last ∧ leftValue=rightValue := by
  have same:=actual_history_store_event_unique_of_program_points cfg profile valid trace complete w points
    first last byte leftValue rightValue leftWrite rightWrite
  subst last
  exact ⟨rfl,actual_history_write_payload_unique cfg profile trace w.rf w.co w.sc
    first byte leftValue rightValue leftWrite rightWrite⟩

#print axioms actual_history_store_event_unique_of_program_points
#print axioms actual_history_store_unique_of_program_points

#print axioms actual_history_store_event_unique
#print axioms actual_history_store_unique

#print axioms actual_history_global_layoutAt_injective
#print axioms actual_history_write_payload_unique
#print axioms actual_history_writers_same_stage
end MoEPipeline
