import Kernels.Elementwise.NativeCorrectnessFrameProof
import Common.Proof.Witness.IndependentWriterWitnessRules

namespace Elementwise.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- The original executable Oracle and steps, under the enlarged environment.
The actual entire checked global domain is supplied separately. -/
def witnessExecution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (larger : MemoryEnvironment) :
    ExecutionCandidate (extendedKernel p profile initial larger) :=
  ⟨(Elementwise.witnessExecution p profile initial xs alpha beta).oracle,
    (Elementwise.witnessExecution p profile initial xs alpha beta).steps⟩

def witnessObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (domain : GlobalObservationDomain larger.layout) :
    ObservedExecution (extendedKernel p profile initial larger) :=
  ⟨witnessExecution p profile initial xs alpha beta larger,domain,resultMemory p initial xs alpha beta⟩

theorem witness_execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger) :
    (witnessExecution p profile initial xs alpha beta larger).Complete :=
  (complete_iff p profile initial xs alpha beta pre larger extension _).mp
    (Elementwise.witness_execution_complete p profile initial xs alpha beta pre)

theorem witness_raw_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout) :
    (witnessExecution p profile initial xs alpha beta larger).events.Pairwise sameThreadIncreasing := by
  rw [← program_events_eq p profile initial xs alpha beta pre larger extension]
  exact Elementwise.witness_raw_increasing p profile initial xs alpha beta pre

theorem witness_events_increasing (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout) :
    (witnessObserved p profile initial xs alpha beta pre larger domain).events.Pairwise sameThreadIncreasing := by
  let e:=witnessObserved p profile initial xs alpha beta pre larger domain
  have hobs : e.observerEvents.Pairwise sameThreadIncreasing := by
    unfold ObservedExecution.observerEvents
    rw [List.pairwise_map]
    apply List.pairwise_of_forall
    intro a b first last hfirst hlast heq
    cases hfirst
  have hobsnone (event : Event SymbolicByte) (he : event ∈ e.observerEvents) : event.programPoint=none := by
    obtain ⟨site,hs,rfl⟩:=List.mem_map.mp he
    rfl
  change e.events.Pairwise sameThreadIncreasing
  unfold ObservedExecution.events
  apply List.pairwise_append.mpr
  refine ⟨?_,hobs,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨?_,by simp,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨by simp,witness_raw_increasing p profile initial xs alpha beta pre larger extension domain,?_⟩
      intro x hx y hy a b hxa hyb heq
      have hxeq:=List.mem_singleton.mp hx
      subst x
      cases hxa
    · intro x hx y hy a b hxa hyb heq
      have hyeq:=List.mem_singleton.mp hy
      subst y
      cases hyb
  · intro x hx y hy a b hxa hyb heq
    rw [hobsnone y hy] at hyb
    cases hyb
#print axioms witness_raw_increasing
#print axioms witness_events_increasing


theorem witness_program_points_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp _ (witness_events_increasing p profile initial xs alpha beta pre larger extension domain)
  intro x y hxy first hfirst last hlast heq
  subst last
  have hbad:=hxy first first hfirst hlast rfl
  omega

theorem witness_po_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : ((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).po x y) :
    x<y := by
  let g:=(witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc
  obtain ⟨first,last,hfirst,hlast,hbefore⟩:=h
  change g.programPoint x=some first at hfirst
  change g.programPoint y=some last at hlast
  have hne : x≠y := by
    intro heq;subst y
    exact first.before_irreflexive (by
      have hp : first=last:=Option.some.inj (hfirst.symm.trans hlast)
      simpa only [hp] using hbefore)
  by_contra hnot
  have hrev : y<x:=by omega
  cases hx : g.event? x with
  | none=>simp [ExecutionGraph.programPoint,hx] at hfirst
  | some ex=>
    cases hy : g.event? y with
    | none=>simp [ExecutionGraph.programPoint,hy] at hlast
    | some ey=>
      simp only [ExecutionGraph.programPoint,hx,Option.bind_some] at hfirst
      simp only [ExecutionGraph.programPoint,hy,Option.bind_some] at hlast
      obtain ⟨hxb,hxval⟩:=List.getElem?_eq_some_iff.mp hx
      obtain ⟨hyb,hyval⟩:=List.getElem?_eq_some_iff.mp hy
      have hpair:=(witness_events_increasing p profile initial xs alpha beta pre larger extension domain).rel_getElem_of_lt hyb hxb hrev
      rw [hyval,hxval] at hpair
      have hbad:=hpair last first hlast hfirst hbefore.1.symm
      have hb:=hbefore.2
      omega
#print axioms witness_program_points_unique
#print axioms witness_execution_complete
#print axioms witness_program_points_unique
#print axioms witness_po_forward
end
end Elementwise.NativeFrame
