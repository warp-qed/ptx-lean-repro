import Kernels.AmpereTiledMatmul.WitnessBarrierSourceProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem barrier_program_point (g : ExecutionGraph SymbolicByte) (returning : Bool)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : barrierLookup g returning id=some (point,use)) :
    g.programPoint id=some point := by
  cases returning with
  | false=>exact barrier_arrival_program_point g id point use found
  | true=>
    obtain ⟨event,actual,origin,_⟩:=g.return_info id point use found
    simp [ExecutionGraph.programPoint,actual,Event.programPoint,origin,EventOrigin.programPoint]

/-- A chosen actual-source matching, shared by arrivals and returns.
The labels are not a new dense-generation rule on arbitrary executions. -/
noncomputable def sourceBarrierMatching {launch : KernelLaunch}
    (e : ObservedExecution launch) : BarrierMatching:=
  ⟨fun id=>match e.events[id]?.bind Event.programPoint with
    | some point=>2*((point.instruction-82)/15)+((point.instruction-82)%15)/4
    | none=>0⟩

theorem source_barrier_generation {launch : KernelLaunch} (e : ObservedExecution launch)
    (returning : Bool)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse) (slice : Nat) (side : Bool)
    (found : barrierLookup (e.toGraph rf co sc) returning id=some (point,use))
    (clock : point.instruction=(if side then 86 else 82)+15*slice) :
    (sourceBarrierMatching e).generation id=2*slice+(if side then 1 else 0) := by
  have pointHere:=barrier_program_point (e.toGraph rf co sc) returning id point use found
  change (e.events[id]?.bind Event.programPoint)=some point at pointHere
  simp only [sourceBarrierMatching,pointHere]
  rw [clock]
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem barrier_clock_order (firstSlice secondSlice : Nat) (firstSide secondSide : Bool)
    (ordered : (if firstSide then 86 else 82)+15*firstSlice<
      (if secondSide then 86 else 82)+15*secondSlice) :
    2*firstSlice+(if firstSide then 1 else 0)<2*secondSlice+(if secondSide then 1 else 0) := by
  cases firstSide <;> cases secondSide <;> simp_all <;> omega

theorem graph_barrier_matching_unique (returning : Bool) (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat) (firstPoint secondPoint : ProgramPoint) (firstUse secondUse : BarrierUse)
    (firstHere : barrierLookup ((observed p profile initial a b pre).toGraph rf co sc) returning first=
      some (firstPoint,firstUse))
    (secondHere : barrierLookup ((observed p profile initial a b pre).toGraph rf co sc) returning second=
      some (secondPoint,secondUse))
    (sameThread : firstPoint.thread=secondPoint.thread)
    (sameGeneration : (sourceBarrierMatching (observed p profile initial a b pre)).generation first=
      (sourceBarrierMatching (observed p profile initial a b pre)).generation second) : first=second := by
  let e:=observed p profile initial a b pre
  obtain ⟨firstThread,firstActive,firstSlice,firstSide,firstEq,firstUseEq⟩:=
    graph_barrier_source returning p profile initial a b pre rf co sc first firstPoint firstUse firstHere
  obtain ⟨secondThread,secondActive,secondSlice,secondSide,secondEq,secondUseEq⟩:=
    graph_barrier_source returning p profile initial a b pre rf co sc second secondPoint secondUse secondHere
  have firstGeneration:=source_barrier_generation e returning rf co sc first firstPoint firstUse
    firstSlice.val firstSide firstHere (by rw [firstEq];rfl)
  have secondGeneration:=source_barrier_generation e returning rf co sc second secondPoint secondUse
    secondSlice.val secondSide secondHere (by rw [secondEq];rfl)
  have numeric : 2*firstSlice.val+(if firstSide then 1 else 0)=
      2*secondSlice.val+(if secondSide then 1 else 0):=
    firstGeneration.symm.trans (sameGeneration.trans secondGeneration)
  obtain ⟨sliceEq,sideEq⟩:=ld_index_injective firstSlice.val secondSlice.val firstSide secondSide numeric
  have threadEq : (geometry p).threadId firstThread=(geometry p).threadId secondThread:=by
    simpa only [firstEq,secondEq,sourceBarrierPoint] using sameThread
  have pointEq : firstPoint=secondPoint:=by
    rw [firstEq,secondEq]
    simp only [sourceBarrierPoint,threadEq,sliceEq,sideEq]
  have useEq : firstUse=secondUse:=firstUseEq.trans secondUseEq.symm
  rw [← pointEq,← useEq] at secondHere
  exact barrier_id_unique_of_projection _ returning
    (observed_barrier_projection_nodup returning p profile initial a b pre)
      first second (firstPoint,firstUse) firstHere secondHere

theorem graph_barrier_generation_order (returning : Bool) (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat) (firstPoint secondPoint : ProgramPoint) (firstUse secondUse : BarrierUse)
    (firstHere : barrierLookup ((observed p profile initial a b pre).toGraph rf co sc) returning first=
      some (firstPoint,firstUse))
    (secondHere : barrierLookup ((observed p profile initial a b pre).toGraph rf co sc) returning second=
      some (secondPoint,secondUse))
    (ordered : ((observed p profile initial a b pre).toGraph rf co sc).po first second) :
    (sourceBarrierMatching (observed p profile initial a b pre)).generation first<
      (sourceBarrierMatching (observed p profile initial a b pre)).generation second := by
  let e:=observed p profile initial a b pre
  obtain ⟨firstThread,firstActive,firstSlice,firstSide,firstEq,_⟩:=
    graph_barrier_source returning p profile initial a b pre rf co sc first firstPoint firstUse firstHere
  obtain ⟨secondThread,secondActive,secondSlice,secondSide,secondEq,_⟩:=
    graph_barrier_source returning p profile initial a b pre rf co sc second secondPoint secondUse secondHere
  have firstGeneration:=source_barrier_generation e returning rf co sc first firstPoint firstUse
    firstSlice.val firstSide firstHere (by rw [firstEq];rfl)
  have secondGeneration:=source_barrier_generation e returning rf co sc second secondPoint secondUse
    secondSlice.val secondSide secondHere (by rw [secondEq];rfl)
  obtain ⟨px,py,pxHere,pyHere,relation⟩:=ordered
  have pxEq : px=firstPoint:=Option.some.inj
    (pxHere.symm.trans (barrier_program_point (e.toGraph rf co sc) returning first firstPoint firstUse firstHere))
  have pyEq : py=secondPoint:=Option.some.inj
    (pyHere.symm.trans (barrier_program_point (e.toGraph rf co sc) returning second secondPoint secondUse secondHere))
  rw [pxEq,pyEq,firstEq,secondEq] at relation
  simp only [ProgramPoint.before,sourceBarrierPoint] at relation
  have clock : (if firstSide then 86 else 82)+15*firstSlice.val<
      (if secondSide then 86 else 82)+15*secondSlice.val:=by omega
  change (sourceBarrierMatching e).generation first<(sourceBarrierMatching e).generation second
  rw [firstGeneration,secondGeneration]
  exact barrier_clock_order firstSlice.val secondSlice.val firstSide secondSide clock

theorem source_barrier_pair_po (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) (side : Bool)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile c.initial c.a c.b c.pre).toGraph rf co sc).po
      (sourceBarrierId false p profile c slice side) (sourceBarrierId true p profile c slice side) := by
  let e:=observed p profile c.initial c.a c.b c.pre
  have arrival:=source_barrier_found false p profile c slice side rf co sc
  have returned:=source_barrier_found true p profile c slice side rf co sc
  refine ⟨_,_,barrier_program_point (e.toGraph rf co sc) false _ _ _ arrival,
    barrier_program_point (e.toGraph rf co sc) true _ _ _ returned,?_⟩
  exact ⟨rfl,Or.inr ⟨rfl,by change (0 : Nat)<1;decide⟩⟩

#print axioms graph_barrier_matching_unique
#print axioms graph_barrier_generation_order
#print axioms source_barrier_pair_po
end AmpereTiledMatmul.Witness
