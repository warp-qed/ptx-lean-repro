import Common.PTX.MemoryModel.Protocols.Barrier
import Common.Proof.Execution.Trace.ProgramIdentityGraphRules
namespace PTX.Model
namespace ExecutionGraph
universe u
variable {Byte : Type u}

/-- Finite inventories of actual full-CTA invocations. This is proof data:
it does not add a barrier rule or impose a schedule on accepted executions. -/
structure FullCTASourceInventory (g : ExecutionGraph Byte) (geometry : LaunchGeometry)
    (count : Nat) where
  point : ThreadCoord geometry → Fin count → ProgramPoint
  owner : ∀ t i,(point t i).thread=geometry.threadId t
  slot : ∀ t i,(point t i).slot=0
  phase : ∀ t i,(point t i).phase=0
  ordered : ∀ t,StrictMono (fun i=>(point t i).instruction)
  arrival : ∀ t i,∃ id,g.barrierArrival? id=some (point t i,⟨0,none,true⟩)
  arrivals : ∀ id p use,g.barrierArrival? id=some (p,use) →
    ∃ t i,p=point t i ∧ use=⟨0,none,true⟩
  returns : ∀ id p use,g.barrierReturn? id=some (p,use) →
    ∃ t i,⟨p.thread,p.instruction,0,0⟩=point t i ∧
      p.slot=1 ∧ p.phase=1 ∧ use=⟨0,none,true⟩

namespace FullCTASourceInventory
variable {g : ExecutionGraph Byte} {geometry : LaunchGeometry} {count : Nat}
variable (source : FullCTASourceInventory g geometry count)

noncomputable def ordinal (point : ProgramPoint) : Nat := by
  classical
  exact if found : ∃ t i,(source.point t i).thread=point.thread ∧
      (source.point t i).instruction=point.instruction then
    (Classical.choose (Classical.choose_spec found)).val else 0

theorem ordinal_at (t : ThreadCoord geometry) (i : Fin count) (p : ProgramPoint)
    (owner : p.thread=(source.point t i).thread)
    (clock : p.instruction=(source.point t i).instruction) :
    source.ordinal p=i.val := by
  classical
  have found : ∃ t i,(source.point t i).thread=p.thread ∧
      (source.point t i).instruction=p.instruction:=⟨t,i,owner.symm,clock.symm⟩
  simp only [ordinal,dif_pos found]
  let otherT:=Classical.choose found
  let otherI:=Classical.choose (Classical.choose_spec found)
  have selected : (source.point otherT otherI).thread=p.thread ∧
      (source.point otherT otherI).instruction=p.instruction :=
    Classical.choose_spec (Classical.choose_spec found)
  have sameT : otherT=t := geometry.threadId_injective (by
    rw [←source.owner otherT otherI,←source.owner t i]
    exact selected.1.trans owner)
  have sameClock : (source.point t otherI).instruction=(source.point t i).instruction:=by
    have selectedClock : (source.point t otherI).instruction=p.instruction := by
      simpa only [sameT] using selected.2
    exact selectedClock.trans clock
  have sameI : otherI=i := (source.ordered t).injective sameClock
  exact congrArg Fin.val sameI

noncomputable def matching : BarrierMatching :=
  ⟨fun id=>match g.programPoint id with
    | some point=>source.ordinal point
    | none=>0⟩

theorem matching_at (id : Nat) (point : ProgramPoint) (t : ThreadCoord geometry)
    (i : Fin count) (here : g.programPoint id=some point)
    (owner : point.thread=(source.point t i).thread)
    (clock : point.instruction=(source.point t i).instruction) :
    source.matching.generation id=i.val := by
  simp only [matching,here]
  exact source.ordinal_at t i point owner clock

theorem arrival_generation (id : Nat) (t : ThreadCoord geometry) (i : Fin count)
    (here : g.barrierArrival? id=some (source.point t i,⟨0,none,true⟩)) :
    source.matching.generation id=i.val := by
  obtain ⟨event,found,origin,kind⟩:=g.arrival_info id _ _ here
  apply source.matching_at id (source.point t i) t i
  · simp [ExecutionGraph.programPoint,found,Event.programPoint,origin,EventOrigin.programPoint]
  · rfl
  · rfl

theorem return_generation (id : Nat) (point : ProgramPoint) (t : ThreadCoord geometry)
    (i : Fin count) (use : BarrierUse) (here : g.barrierReturn? id=some (point,use))
    (normalized : ⟨point.thread,point.instruction,0,0⟩=source.point t i) :
    source.matching.generation id=i.val := by
  obtain ⟨event,found,origin,kind⟩:=g.return_info id _ _ here
  apply source.matching_at id point t i
  · simp [ExecutionGraph.programPoint,found,Event.programPoint,origin,EventOrigin.programPoint]
  · have equal:=congrArg (fun q : ProgramPoint=>q.thread) normalized
    exact equal
  · have equal:=congrArg (fun q : ProgramPoint=>q.instruction) normalized
    exact equal

theorem fullCTA (unique : g.uniqueProgramPoints) :
    g.FullCTABarrierRules geometry source.matching := by
  have paired : g.PairedBarrierReturns source.matching := by
    intro ret point use found
    obtain ⟨t,i,normalized,slot,phase,rfl⟩:=source.returns ret point use found
    obtain ⟨arrival,arrivalHere⟩:=source.arrival t i
    refine ⟨slot,phase,arrival,?_,?_⟩
    · rw [normalized];exact arrivalHere
    · exact (source.arrival_generation arrival t i arrivalHere).trans
        (source.return_generation ret point t i _ found normalized).symm
  refine ⟨?_,?_,?_,?_,?_,?_,paired⟩
  · intro id point use found
    obtain ⟨t,i,pointEq,useEq⟩:=source.arrivals id point use found
    rw [useEq];decide
  · intro ret point use found
    obtain ⟨slot,phase,arrival,arrivalHere,generation⟩:=paired ret point use found
    refine ⟨arrival,⟨⟨point.thread,point.instruction,0,0⟩,use,arrivalHere,rfl,rfl,generation⟩,?_⟩
    obtain ⟨ae,ha,oa,ka⟩:=g.arrival_info arrival _ _ arrivalHere
    obtain ⟨re,hr,orr,kr⟩:=g.return_info ret point use found
    refine ⟨⟨point.thread,point.instruction,0,0⟩,point,?_,?_,rfl,Or.inr ⟨rfl,?_⟩⟩
    · simp [ExecutionGraph.programPoint,ha,Event.programPoint,oa,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hr,Event.programPoint,orr,EventOrigin.programPoint]
    · change (0:Nat)<point.phase
      rw [phase]
      exact Nat.zero_lt_succ 0
  · intro first last point actual useA useB foundA foundB sameThread sameResource sameGeneration
    obtain ⟨ta,i,rfl,rfl⟩:=source.arrivals first point useA foundA
    obtain ⟨tb,j,rfl,rfl⟩:=source.arrivals last actual useB foundB
    have sameT : ta=tb:=geometry.threadId_injective (by
      rw [←source.owner ta i,←source.owner tb j];exact sameThread)
    have sameI : i=j:=Fin.ext (by
      rw [source.arrival_generation first ta i foundA,source.arrival_generation last tb j foundB] at sameGeneration
      exact sameGeneration)
    obtain ⟨ae,ha,oa,ka⟩:=g.arrival_info first _ _ foundA
    obtain ⟨be,hb,ob,kb⟩:=g.arrival_info last _ _ foundB
    apply unique first last (source.point ta i)
    · simp [ExecutionGraph.programPoint,ha,Event.programPoint,oa,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hb,Event.programPoint,ob,EventOrigin.programPoint,←sameT,←sameI]
  · intro first last point actual useA useB foundA foundB sameThread sameResource before
    obtain ⟨ta,i,rfl,rfl⟩:=source.arrivals first point useA foundA
    obtain ⟨tb,j,rfl,rfl⟩:=source.arrivals last actual useB foundB
    have sameT : ta=tb:=geometry.threadId_injective (by
      rw [←source.owner ta i,←source.owner tb j];exact sameThread)
    obtain ⟨ae,ha,oa,ka⟩:=g.arrival_info first _ _ foundA
    obtain ⟨be,hb,ob,kb⟩:=g.arrival_info last _ _ foundB
    obtain ⟨p,q,hp,hq,emitter,order⟩:=before
    have pEq : p=source.point ta i:=Option.some.inj (hp.symm.trans (by
      simp [ExecutionGraph.programPoint,ha,Event.programPoint,oa,EventOrigin.programPoint]))
    have qEq : q=source.point tb j:=Option.some.inj (hq.symm.trans (by
      simp [ExecutionGraph.programPoint,hb,Event.programPoint,ob,EventOrigin.programPoint]))
    rw [pEq,qEq,←sameT] at order
    have clockLt : (source.point ta i).instruction<(source.point ta j).instruction := by
      rcases order with direct | ⟨sameClock,phaseLt⟩
      · exact direct
      · rw [source.phase ta i,source.phase ta j] at phaseLt;omega
    have indexLt : i<j := (source.ordered ta).lt_iff_lt.mp clockLt
    rw [source.arrival_generation first ta i foundA,source.arrival_generation last tb j foundB]
    exact indexLt
  · intro ret point use found full thread member sameCTA
    obtain ⟨t,i,normalized,slot,phase,rfl⟩:=source.returns ret point use found
    obtain ⟨coord,coordHere,coordEq⟩:=List.mem_map.mp member
    obtain ⟨arrival,arrivalHere⟩:=source.arrival coord i
    apply Or.inl
    refine ⟨arrival,source.point coord i,⟨0,none,true⟩,arrivalHere,?_,rfl,?_⟩
    · exact (source.owner coord i).trans coordEq
    · exact (source.arrival_generation arrival coord i arrivalHere).trans
        (source.return_generation ret point t i _ found normalized).symm
  · intro ret point use n found countEq
    obtain ⟨t,i,normalized,slot,phase,rfl⟩:=source.returns ret point use found
    cases countEq

#print axioms ordinal_at
#print axioms fullCTA
end FullCTASourceInventory
end ExecutionGraph
end PTX.Model
