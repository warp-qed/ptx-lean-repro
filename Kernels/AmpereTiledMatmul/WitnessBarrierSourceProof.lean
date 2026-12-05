import Kernels.AmpereTiledMatmul.WitnessBarrierGlobalProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def barrierLookup (g : ExecutionGraph SymbolicByte) (returning : Bool) (id : Nat) :
    Option (ProgramPoint × BarrierUse):=(g.event? id).bind (barrierProjection returning)

theorem barrier_id_unique_of_projection (g : ExecutionGraph SymbolicByte) (returning : Bool)
    (unique : (barrierRecords returning g.events).Nodup) (x y : Nat)
    (record : ProgramPoint × BarrierUse)
    (hx : barrierLookup g returning x=some record)
    (hy : barrierLookup g returning y=some record) : x=y := by
  have hpairs:=List.pairwise_filterMap.mp
    (show List.Pairwise (fun p q : ProgramPoint × BarrierUse=>p≠q)
      (g.events.filterMap (barrierProjection returning)) from unique)
  unfold barrierLookup at hx hy
  cases hxe : g.event? x with
  | none=>simp [hxe] at hx
  | some ex=>
    cases hye : g.event? y with
    | none=>simp [hye] at hy
    | some ey=>
      simp only [hxe,Option.bind_some] at hx
      simp only [hye,Option.bind_some] at hy
      obtain ⟨hxb,hxval⟩:=List.getElem?_eq_some_iff.mp hxe
      obtain ⟨hyb,hyval⟩:=List.getElem?_eq_some_iff.mp hye
      by_contra different
      rcases Nat.lt_or_gt_of_ne different with less|greater
      · have bad:=hpairs.rel_getElem_of_lt hxb hyb less
        rw [hxval,hyval] at bad
        exact bad record hx record hy rfl
      · have bad:=hpairs.rel_getElem_of_lt hyb hxb greater
        rw [hyval,hxval] at bad
        exact bad record hy record hx rfl

theorem graph_barrier_source (returning : Bool) (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : barrierLookup ((observed p profile initial a b pre).toGraph rf co sc)
      returning id=some (point,use)) :
    ∃ (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
      (slice : Fin (p.k.toNat/16)) (side : Bool),
      point=sourceBarrierPoint p thread slice.val side returning ∧ use=⟨0,none,true⟩ := by
  let e:=observed p profile initial a b pre
  have projection : ((e.toGraph rf co sc).event? id).bind (barrierProjection returning)=some (point,use):=found
  have projected : (point,use)∈barrierRecords returning e.events:=by
    cases actual : (e.toGraph rf co sc).event? id with
    | none=>simp [actual] at projection
    | some event=>
      have eventMember : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,actual⟩
      have selected : barrierProjection returning event=some (point,use):=by
        simpa only [actual,Option.bind_some] using projection
      exact List.mem_filterMap.mpr ⟨event,eventMember,selected⟩
  change (point,use)∈barrierRecords returning (observed p profile initial a b pre).events at projected
  rw [observed_barrier_projection] at projected
  obtain ⟨thread,_,member⟩:=List.mem_flatMap.mp projected
  cases active : tileInactive p thread p.m p.n with
  | true=>
    simp only [activeBarrierRecords,active,↓reduceIte] at member
    exact False.elim (List.not_mem_nil member)
  | false=>
    simp only [activeBarrierRecords,active,↓reduceIte] at member
    obtain ⟨slice,bound,side,recordEq⟩:=
      source_barrier_records_cases returning p thread (p.k.toNat/16) (point,use) member
    exact ⟨thread,active,⟨slice,bound⟩,side,congrArg Prod.fst recordEq,congrArg Prod.snd recordEq⟩

/-- Every expected source invocation is present in the SAME whole observed
interpreter graph, with the original arrival/return event shapes. -/
theorem source_barrier_graph_found (returning : Bool) (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (side : Bool) :
    ∃ id,∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      barrierLookup ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc) returning id=
        some (sourceBarrierPoint p c.thread slice.val side returning,⟨0,none,true⟩) := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let record : ProgramPoint × BarrierUse:=
    (sourceBarrierPoint p c.thread slice.val side returning,⟨0,none,true⟩)
  have projected : record∈barrierRecords returning (e.execution.threadEvents c.thread):=by
    have listEq : barrierRecords returning (e.execution.threadEvents c.thread)=
        sourceBarrierRecords returning p c.thread (p.k.toNat/16):=by
      simpa only [e,observed,c.active,Bool.false_eq_true,ite_false] using
        execution_thread_barrier_records returning p profile c.initial c.a c.b c.pre c.thread
    exact Eq.mpr (congrArg (fun records=>record∈records) listEq)
      (source_barrier_record_mem returning p c.thread (p.k.toNat/16) slice side)
  obtain ⟨event,threadMember,selected⟩:=List.mem_filterMap.mp projected
  have nativeMember : event∈e.execution.events:=
    (e.execution.event_mem event).mpr ⟨c.thread,threadMember⟩
  have globalMember : event∈e.events:=by
    change event∈[⟨.boundary p.launch,.boundary .kernelStart⟩]++e.execution.events++
      [⟨.boundary p.launch,.boundary .kernelEnd⟩]++e.observerEvents
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ nativeMember))
  obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp globalMember
  refine ⟨id,?_⟩
  intro rf co sc
  change (e.events[id]?).bind (barrierProjection returning)=some record
  rw [here]
  exact selected

noncomputable def sourceBarrierId (returning : Bool) (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (side : Bool) : Nat:=
  Classical.choose (source_barrier_graph_found returning p profile c slice side)

theorem source_barrier_found (returning : Bool) (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16)) (side : Bool)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    barrierLookup ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc) returning
      (sourceBarrierId returning p profile c slice side)=
        some (sourceBarrierPoint p c.thread slice.val side returning,⟨0,none,true⟩):=
  Classical.choose_spec (source_barrier_graph_found returning p profile c slice side) rf co sc

#print axioms graph_barrier_source
#print axioms source_barrier_graph_found
#print axioms source_barrier_found
end AmpereTiledMatmul.Witness
