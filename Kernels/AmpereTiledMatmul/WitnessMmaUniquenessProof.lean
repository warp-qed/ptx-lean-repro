import Kernels.AmpereTiledMatmul.WitnessGlobalMmaProjectionProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem mma_event_point (g : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : Mma16816Record)
    (found : g.mma16816? id=some (point,record)) :
    (g.event? id).bind mmaEventPoint=some point := by
  unfold ExecutionGraph.mma16816? at found
  cases actual : g.event? id with
  | none=>simp only [actual] at found;cases found
  | some item=>
    rcases item with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [mmaEventPoint]

/-- Multiplicity is checked on actual event IDs, without assuming a protocol
or global program-point uniqueness. -/
theorem mma_id_unique_of_projection (g : ExecutionGraph SymbolicByte)
    (unique : (mmaPoints g.events).Nodup) (x y : Nat)
    (point : ProgramPoint) (rx ry : Mma16816Record)
    (first : g.mma16816? x=some (point,rx))
    (second : g.mma16816? y=some (point,ry)) : x=y := by
  have hx:=mma_event_point g x point rx first
  have hy:=mma_event_point g y point ry second
  have hpairs:=List.pairwise_filterMap.mp
    (show List.Pairwise (fun p q : ProgramPoint=>p≠q)
      (g.events.filterMap mmaEventPoint) from unique)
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
        exact bad point hx point hy rfl
      · have bad:=hpairs.rel_getElem_of_lt hyb hxb greater
        rw [hyval,hxval] at bad
        exact bad point hy point hx rfl

theorem graph_mma_matching_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat) (firstPoint secondPoint : ProgramPoint)
    (firstRecord secondRecord : Mma16816Record)
    (firstHere : ((observed p profile initial a b pre).toGraph rf co sc).mma16816? first=
      some (firstPoint,firstRecord))
    (secondHere : ((observed p profile initial a b pre).toGraph rf co sc).mma16816? second=
      some (secondPoint,secondRecord))
    (sameThread : firstPoint.thread=secondPoint.thread)
    (sameGeneration : (sourceMmaMatching (observed p profile initial a b pre)).generation first=
      (sourceMmaMatching (observed p profile initial a b pre)).generation second) : first=second := by
  let e:=observed p profile initial a b pre
  obtain ⟨firstThread,firstSlice,_,_,firstEq⟩:=
    graph_mma_slice p profile initial a b pre rf co sc first firstPoint firstRecord firstHere
  obtain ⟨secondThread,secondSlice,_,_,secondEq⟩:=
    graph_mma_slice p profile initial a b pre rf co sc second secondPoint secondRecord secondHere
  have firstClock : firstPoint.instruction=85+15*firstSlice:=by rw [firstEq]
  have secondClock : secondPoint.instruction=85+15*secondSlice:=by rw [secondEq]
  have firstGeneration:=source_mma_generation e rf co sc first firstPoint firstRecord firstSlice firstHere firstClock
  have secondGeneration:=source_mma_generation e rf co sc second secondPoint secondRecord secondSlice secondHere secondClock
  have sliceEq : firstSlice=secondSlice:=by
    change (sourceMmaMatching e).generation first=(sourceMmaMatching e).generation second at sameGeneration
    omega
  have threadEq : (geometry p).threadId firstThread=(geometry p).threadId secondThread:=by
    simpa only [firstEq,secondEq] using sameThread
  have pointEq : firstPoint=secondPoint:=by rw [firstEq,secondEq,threadEq,sliceEq]
  rw [← pointEq] at secondHere
  exact mma_id_unique_of_projection _ (observed_mma_projection_nodup p profile initial a b pre)
    first second firstPoint firstRecord secondRecord firstHere secondHere

/-- An arbitrary actual record at a source point is the record already
extracted from the interpreter, not a newly inserted idealized event. -/
theorem source_mma_record_identity (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (record : Mma16816Record)
    (found : ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).mma16816? id=
      some (sourceMmaPoint p c slice,record)) :
    id=(sourceMmaEvent p profile c slice).id ∧ record=sourceMmaRecord p profile c slice := by
  let e:=observed p profile c.initial c.a c.b c.pre
  have canonical:=(sourceMmaEvent p profile c slice).found rf co sc
  change (e.toGraph rf co sc).mma16816? (sourceMmaEvent p profile c slice).id=
    some (sourceMmaPoint p c slice,sourceMmaRecord p profile c slice) at canonical
  have idEq:=mma_id_unique_of_projection _ (observed_mma_projection_nodup p profile c.initial c.a c.b c.pre)
    id (sourceMmaEvent p profile c slice).id (sourceMmaPoint p c slice)
      record (sourceMmaRecord p profile c slice) found canonical
  refine ⟨idEq,?_⟩
  change (e.toGraph rf co sc).mma16816? id=some (sourceMmaPoint p c slice,record) at found
  rw [idEq] at found
  exact congrArg Prod.snd (Option.some.inj (found.symm.trans canonical))

#print axioms graph_mma_matching_unique
#print axioms source_mma_record_identity
end AmpereTiledMatmul.Witness
