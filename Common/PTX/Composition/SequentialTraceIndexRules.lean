import Common.PTX.Composition.SequentialTraceAPIRules

namespace PTX.Model.SequentialTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
variable {stages : List SequentialStage} {initial final : InitialMemory}

/-- Successful lookup recovers the exact global event index. Stage offsets
only encode identity; they are not used to manufacture program order. -/
theorem locate_eventIndex (trace : SequentialTrace stages initial final)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located) :
    trace.eventIndex located=id := by
  induction trace generalizing id located with
  | nil memory=>simp [locate,locations] at found
  | @cons stage rest incoming outgoing head nextIncoming tail ih=>
    by_cases inHead : id < head.events.length
    · have actual:=locate_head head tail ⟨id,inHead⟩
      have same:=Option.some.inj (found.symm.trans actual)
      subst located
      simp only [eventIndex,offset,Nat.zero_add]
    · have splitId : id=head.events.length+(id-head.events.length) := by omega
      rw [splitId,locate_tail] at found
      cases next : tail.locate (id-head.events.length) with
      | none=>simp [next] at found
      | some source=>
        simp only [next,Option.map_some,Option.some.injEq] at found
        subst located
        have sourceIndex:=ih _ _ next
        simp only [eventIndex] at sourceIndex
        change (head.events.length+tail.offset source.stage)+source.localId.val=id
        omega

theorem locate_injective (trace : SequentialTrace stages initial final)
    (first last : Nat) (located : SequentialLocatedEvent)
    (left : trace.locate first=some located) (right : trace.locate last=some located) :
    first=last :=
  (locate_eventIndex trace first located left).symm.trans
    (locate_eventIndex trace last located right)

/-- Every local event of every actual stage is covered by the global
indexing, including all original async and observer events. -/
theorem locate_at_stage (trace : SequentialTrace stages initial final)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (member : trace.snapshots[stage]?=some snapshot)
    (localId : Fin snapshot.events.length) :
    trace.locate (trace.offset stage+localId.val)=some ⟨stage,snapshot,localId⟩ := by
  induction trace generalizing stage snapshot with
  | nil memory=>simp [snapshots] at member
  | @cons first rest incoming outgoing head nextIncoming tail ih=>
    cases stage with
    | zero=>
      simp only [snapshots,List.getElem?_cons_zero,Option.some.injEq] at member
      subst snapshot
      simpa only [offset,Nat.zero_add] using
        (locate_head (initial:=incoming) (stage:=first) head tail localId)
    | succ stage=>
      simp only [snapshots,List.getElem?_cons_succ] at member
      change (cons head tail).locate
        (head.events.length+tail.offset stage+localId.val)=_
      rw [Nat.add_assoc,locate_tail]
      rw [ih stage snapshot member localId]
      rfl

/-- This is the actual source-write reindexing needed by a shared stream
rf/co witness;it does not select such a witness or relax its memory laws. -/
theorem writes_at_stage (trace : SequentialTrace stages initial final)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (member : trace.snapshots[stage]?=some snapshot) (localId : Fin snapshot.events.length)
    (byte : PhysicalByte) (value : SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    trace.writes (trace.offset stage+localId.val) byte value ↔
      (snapshot.observed.toGraph rf co sc).toByteGraph.writes localId.val byte value :=
  writes_at_location trace _ _ (locate_at_stage trace stage snapshot member localId)
    byte value rf co sc

theorem reads_at_stage (trace : SequentialTrace stages initial final)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (member : trace.snapshots[stage]?=some snapshot) (localId : Fin snapshot.events.length)
    (byte : PhysicalByte) (value : SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    trace.reads (trace.offset stage+localId.val) byte value ↔
      (snapshot.observed.toGraph rf co sc).toByteGraph.reads localId.val byte value :=
  reads_at_location trace _ _ (locate_at_stage trace stage snapshot member localId)
    byte value rf co sc

#print axioms locate_eventIndex
#print axioms locate_injective
#print axioms locate_at_stage
#print axioms writes_at_stage
#print axioms reads_at_stage
end PTX.Model.SequentialTrace
