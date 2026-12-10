import Common.Proof.Composition.SequentialWriterIntervalRules
import Common.Proof.Composition.SequentialTraceBoundaryRules
import Common.Proof.Composition.SequentialMemoryAdmissionRules
import Common.Proof.Witness.IndependentWriterObservationRules

namespace PTX.Model
set_option autoImplicit false

/-- A proof-side source invariant for one actual prefix. It is not an
admission predicate and adds no condition to a Kernel Pre or Consistent. -/
def BytePrefixSource (g : ByteGraph SymbolicByte) (limit : Nat)
    (byte : PhysicalByte) (value : SymbolicByte) : Prop :=
  (value=g.initial byte ∧ ∀ write written,g.writes write byte written → limit≤write) ∨
  ∃ write,write<limit ∧ g.writes write byte value

namespace SequentialMemoryPlan
variable {stages : List SequentialStage} {initial final : InitialMemory}

theorem fixed_global_input (plan : SequentialMemoryPlan) (noncollapsing : plan.NonCollapsing)
    (trace : SequentialTrace stages initial final) (handoffs : trace.DirectHandoffs)
    (device : Nat) (offset : BitVec 64) (localByte byte : PhysicalByte)
    (layouts : ∀ snapshot∈trace.snapshots,
      snapshot.kernel.memory.layout ⟨.global device,offset⟩=some localByte)
    (bindings : ∀ stage,plan.resolve trace stage localByte=some byte)
    (notEntry : ∀ snapshot∈trace.snapshots,¬snapshot.kernel.entryParameterByte localByte)
    (root : initial localByte=plan.initialImage trace byte)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[stage]?=some snapshot) :
    snapshot.kernel.initial localByte=plan.imageBefore trace stage byte := by
  have member : snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨stage,found⟩
  cases stage with
  | zero=>
    exact (trace.first_global_input snapshot found device offset localByte
      (layouts snapshot member) (notEntry snapshot member)).trans root
  | succ stage=>
    have bound:=(List.getElem?_eq_some_iff.mp found).1
    have priorBound : stage<trace.snapshots.length:=by omega
    let prior:=trace.snapshots[stage]
    have priorFound : trace.snapshots[stage]?=some prior:=List.getElem?_eq_getElem priorBound
    have priorMember : prior∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨stage,priorFound⟩
    calc
      snapshot.kernel.initial localByte=prior.observed.observed localByte :=
        trace.adjacent_global_input stage prior snapshot priorFound found device offset localByte
          (layouts prior priorMember) (layouts snapshot member) (notEntry snapshot member) handoffs
      _=prior.observed.observe localByte :=
        (prior.observed.observe_allocated device offset localByte (layouts prior priorMember)).symm
      _=plan.exportImage trace stage prior (plan.imageBefore trace stage) byte :=
        (plan.exportImage_allocated noncollapsing trace stage prior (plan.imageBefore trace stage)
          device offset localByte byte (layouts prior priorMember) (bindings stage)).symm
      _=plan.imageBefore trace (stage+1) byte :=
        congrFun (plan.imageBefore_succ trace stage prior priorFound).symm byte

theorem graph_local_write_before_next (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (found : trace.snapshots[stage]?=some snapshot)
    (localByte byte : PhysicalByte) (resolved : plan.resolve trace stage localByte=some byte)
    (write : Nat) (value : SymbolicByte)
    (written : (IndependentWriterWitness.baseGraph snapshot.observed).toByteGraph.writes write localByte value) :
    ∃ actual,actual<trace.offset (stage+1) ∧
      (plan.graph trace rf co sc).toByteGraph.writes actual byte value := by
  have bound : write<snapshot.events.length := by
    obtain ⟨operation,record,_⟩:=written
    change (IndependentWriterWitness.baseGraph snapshot.observed).memory? write=some operation at record
    by_contra outside
    have absent : (IndependentWriterWitness.baseGraph snapshot.observed).event? write=none := by
      change snapshot.events[write]?=none
      exact List.getElem?_eq_none_iff.mpr (by omega)
    simp only [ExecutionGraph.memory?,absent,Option.bind_none] at record
    cases record
  have actual : (plan.graph trace rf co sc).toByteGraph.writes (trace.offset stage+write) byte value :=
    (plan.graph_source_at_stage trace rf co sc stage snapshot found ⟨write,bound⟩ byte value).mpr
      ⟨localByte,resolved,written⟩
  have next:=trace.offset_next stage snapshot found
  exact ⟨trace.offset stage+write,by omega,actual⟩

/-- The actual exported prefix contains either the one root W0 with no
earlier store,or a real earlier store with exactly this payload. Later-stage
writers remain later:prior Observers never acquire their future values. -/
theorem image_before_prefix_source (plan : SequentialMemoryPlan) (noncollapsing : plan.NonCollapsing)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (device : Nat) (offset : BitVec 64) (localByte byte : PhysicalByte)
    (layouts : ∀ snapshot∈trace.snapshots,
      snapshot.kernel.memory.layout ⟨.global device,offset⟩=some localByte)
    (bindings : ∀ stage,plan.resolve trace stage localByte=some byte)
    (inputs : ∀ stage snapshot,trace.snapshots[stage]?=some snapshot →
      snapshot.kernel.initial localByte=plan.imageBefore trace stage byte)
    (stage : Nat) (bound : stage≤trace.snapshots.length) :
    BytePrefixSource (plan.graph trace rf co sc).toByteGraph (trace.offset stage)
      byte (plan.imageBefore trace stage byte) := by
  induction stage with
  | zero=>
    have zero : trace.offset 0=0:=by cases trace <;> rfl
    apply Or.inl
    constructor
    · rfl
    · intro write written actual;rw [zero];omega
  | succ stage ih=>
    have priorBound : stage<trace.snapshots.length:=by omega
    let snapshot:=trace.snapshots[stage]
    have found : trace.snapshots[stage]?=some snapshot:=List.getElem?_eq_getElem priorBound
    have member : snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨stage,found⟩
    have prior:=ih (by omega)
    have exported : plan.imageBefore trace (stage+1) byte=snapshot.observed.observed localByte := by
      rw [plan.imageBefore_succ trace stage snapshot found]
      exact (plan.exportImage_allocated noncollapsing trace stage snapshot (plan.imageBefore trace stage)
        device offset localByte byte (layouts snapshot member) (bindings stage)).trans
        (snapshot.observed.observe_allocated device offset localByte (layouts snapshot member))
    rw [exported]
    rcases IndependentWriterWitness.allocated_observed_payload snapshot.observed (evidence snapshot member)
        device offset localByte (layouts snapshot member) with ⟨sameInitial,noLocal⟩ | ⟨write,written⟩
    · rw [sameInitial,inputs stage snapshot found]
      rcases prior with ⟨root,noEarlier⟩ | ⟨write,before,written⟩
      · refine Or.inl ⟨root,?_⟩
        intro write written actual
        by_contra beforeNext
        have before:=plan.no_writes_in_snapshot trace noncollapsing rf co sc stage snapshot found
          localByte byte (bindings stage) noLocal write written actual (by omega)
        have opposite:=noEarlier write written actual
        omega
      · exact Or.inr ⟨write,Nat.lt_of_lt_of_le before
          (trace.offset_monotone stage (stage+1) (by omega)),written⟩
    · obtain ⟨actual,before,globalWrite⟩:=plan.graph_local_write_before_next trace rf co sc
        stage snapshot found localByte byte (bindings stage) write _ written
      exact Or.inr ⟨actual,before,globalWrite⟩

#print axioms fixed_global_input
#print axioms graph_local_write_before_next
#print axioms image_before_prefix_source
end SequentialMemoryPlan
end PTX.Model
