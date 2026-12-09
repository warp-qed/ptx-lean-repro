import Kernels.HopperMatmulParam.GraphSourceIdentityProof
import Kernels.HopperMatmulParam.SourceCtaLookupProof
import Common.Proof.Witness.BarrierSourceOrdinalRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem graph_cta_return_in_source_thread
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : (w.graph e).barrierReturn? id=some (point,use)) :
    ∃ thread : ThreadCoord (geometry p),
      point.thread=(geometry p).threadId thread ∧ point.slot=1 ∧ point.phase=1 ∧
      (⟨point.thread,point.instruction,0,0⟩,use)∈
        sourceCtaPoints true (e.execution.finalState thread).events := by
  obtain ⟨event,here,origin,kind⟩:=(w.graph e).return_info id point use found
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point observed origin
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  have projected : (⟨point.thread,point.instruction,0,0⟩,use)∈
      sourceCtaPoints true (e.execution.finalState thread).events :=
    List.mem_filterMap.mpr ⟨event,member,by simp [sourceCta?,origin,kind]⟩
  have emitter:=(complete_source_cta_metadata p profile initial a b pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) true _ use projected).1
  have property:=(complete_thread_source_slot_identity p profile initial a b pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)).1.1
  have shape:=property.returns event member point use (by cases event;cases origin;cases kind;rfl)
  exact ⟨thread,emitter,shape.1,shape.2,projected⟩

/-- ALL actual CTA invocations, for every original-Pre complete execution.
The length follows from the fixed entry slice count, including every refill
and any finite polling history; no Consistent premise is used. -/
theorem source_cta_inventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) :
    Nonempty (ExecutionGraph.FullCTASourceInventory (w.graph e) (geometry p)
      (1+p.slices.toNat)) := by
  classical
  let entries (t : ThreadCoord (geometry p)) :=
    sourceCtaPoints false (e.execution.finalState t).events
  have length (t : ThreadCoord (geometry p)) : (entries t).length=1+p.slices.toNat := by
    obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre t
      (e.execution.oracle t) (e.execution.steps t) (complete t)
    have size:=snapshot.source_cta_count a b pre (complete t) false
    have original:=(snapshot.entry.fixed_inputs p initial profile a b pre t
      (e.execution.oracle t)).2.2.2
    rw [original,max_eq_right (show 1≤p.slices.toNat by have lower:=pre.atLeastTwoSlices;omega)] at size
    change (sourceCtaPoints false (runState p profile initial t
      (e.execution.oracle t) (e.execution.steps t)).events).length=_
    rw [snapshot.completedRun]
    exact size
  let index (t : ThreadCoord (geometry p)) (i : Fin (1+p.slices.toNat)) :
      Fin (entries t).length:=⟨i.val,by rw [length t];exact i.isLt⟩
  let entry (t : ThreadCoord (geometry p)) (i : Fin (1+p.slices.toNat)) :=
    (entries t)[(index t i).val]'(index t i).isLt
  have member (t : ThreadCoord (geometry p)) (i : Fin (1+p.slices.toNat)) :
      entry t i∈entries t :=
    List.mem_iff_getElem?.mpr ⟨(index t i).val,List.getElem?_eq_getElem (index t i).isLt⟩
  have metadata (t : ThreadCoord (geometry p)) (i : Fin (1+p.slices.toNat)) :=
    complete_source_cta_metadata p profile initial a b pre t
      (e.execution.oracle t) (e.execution.steps t) (complete t) false
        (entry t i).1 (entry t i).2 (member t i)
  have lookup (t : ThreadCoord (geometry p)) (point : ProgramPoint) (use : BarrierUse)
      (here : (point,use)∈entries t) :
      ∃ i : Fin (1+p.slices.toNat),entry t i=(point,use) := by
    obtain ⟨j,atIndex⟩:=List.mem_iff_getElem?.mp here
    obtain ⟨bound,equal⟩:=List.getElem?_eq_some_iff.mp atIndex
    let i : Fin (1+p.slices.toNat):=⟨j,by rw [←length t];exact bound⟩
    exact ⟨i,equal⟩
  refine ⟨{
    point:=fun t i=>(entry t i).1
    owner:=fun t i=>(metadata t i).1
    slot:=fun t i=>(metadata t i).2.1
    phase:=fun t i=>(metadata t i).2.2.1
    ordered:=?_
    arrival:=?_
    arrivals:=?_
    returns:=?_ }⟩
  · intro t first last before
    have ordered:=complete_thread_source_cta_points_ordered p profile initial a b pre t
      (e.execution.oracle t) (e.execution.steps t) (complete t)
        (kernel_admitted p profile initial).instructions false
    exact ordered.rel_getElem_of_lt (index t first).isLt (index t last).isLt before
  · intro t i
    have found:=source_cta_point_has_graph_arrival p profile initial e w t
      (entry t i).1 (entry t i).2 (member t i)
    simpa only [(metadata t i).2.2.2] using found
  · intro id point use found
    obtain ⟨t,owner,here⟩:=graph_cta_arrival_in_source_thread p profile initial a b pre e w complete id point use found
    obtain ⟨i,equal⟩:=lookup t point use here
    refine ⟨t,i,(congrArg Prod.fst equal).symm,?_⟩
    exact (congrArg Prod.snd equal).symm.trans (metadata t i).2.2.2
  · intro id point use found
    obtain ⟨t,owner,slot,phase,here⟩:=
      graph_cta_return_in_source_thread p profile initial a b pre e w complete id point use found
    have equal:=complete_source_cta_projections_equal p profile initial a b pre t
      (e.execution.oracle t) (e.execution.steps t) (complete t)
    change sourceCtaPoints true (e.execution.finalState t).events=entries t at equal
    rw [equal] at here
    obtain ⟨i,entryEq⟩:=lookup t _ use here
    exact ⟨t,i,(congrArg Prod.fst entryEq).symm,slot,phase,
      (congrArg Prod.snd entryEq).symm.trans (metadata t i).2.2.2⟩

#print axioms graph_cta_return_in_source_thread
#print axioms source_cta_inventory
end HopperMatmulParam
