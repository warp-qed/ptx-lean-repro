import Kernels.HopperMatmul.DescriptorBootstrapMBarrierHistoryProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticWaitLane (site : Fin 132) : Fin 128:=⟨site.val-4,by have h:=site.isLt;omega⟩

def diagnosticSitePoint (stage : Fin 2) (site : Fin 132) : Option ProgramPoint:=
  if site.val=0 then some ⟨(geometry params).threadId (coord params 0),8+stage.val,0,0⟩
  else if site.val=1 then some ⟨(geometry params).threadId (coord params 0),13+3*stage.val,0,0⟩
  else if site.val=2 ∨ site.val=3 then none
  else some ⟨(geometry params).threadId (coord params (diagnosticWaitLane site)),
    waitClock (coord params (diagnosticWaitLane site)) stage,0,0⟩

theorem diagnosticBarrierSiteEvent_programPoint (stage : Fin 2) (site : Fin 132) :
    (diagnosticBarrierSiteEvent stage site).programPoint=diagnosticSitePoint stage site:=by
  unfold diagnosticBarrierSiteEvent diagnosticSitePoint
  split_ifs <;>
    simp_all [initializationEvent,diagnosticThreadArrivalEvent,diagnosticCompleteEvent,
      successfulAcquireEvent,Event.programPoint,EventOrigin.programPoint,diagnosticWaitLane]

theorem diagnosticSitePoint_large (stage : Fin 2) (site : Fin 132) (large : 4≤site.val) :
    diagnosticSitePoint stage site=some
      ⟨(geometry params).threadId (coord params (diagnosticWaitLane site)),
        waitClock (coord params (diagnosticWaitLane site)) stage,0,0⟩:=by
  have n0 : site.val≠0:=by omega
  have n1 : site.val≠1:=by omega
  have n2 : site.val≠2:=by omega
  have n3 : site.val≠3:=by omega
  simp [diagnosticSitePoint,n0,n1,n2,n3]

theorem diagnosticSitePoint_small (stage : Fin 2) (site : Fin 132) (point : ProgramPoint)
    (small : site.val<4) (found : diagnosticSitePoint stage site=some point) :
    point.thread=(geometry params).threadId (coord params 0) ∧
      point.instruction≤13+3*stage.val ∧ point.phase=0:=by
  have choices : site.val=0 ∨ site.val=1 ∨ site.val=2 ∨ site.val=3:=by omega
  rcases choices with zero | one | two | three
  · simp only [diagnosticSitePoint,zero,reduceIte] at found
    have equal:=Option.some.inj found
    rw [←equal]
    exact ⟨rfl,by change 8+stage.val≤13+3*stage.val;omega,rfl⟩
  · have zero : site.val≠0:=by omega
    simp only [diagnosticSitePoint,zero,one,reduceIte] at found
    have equal:=Option.some.inj found
    rw [←equal]
    exact ⟨rfl,Nat.le_refl _,rfl⟩
  · simp [diagnosticSitePoint,two] at found
  · simp [diagnosticSitePoint,three] at found

/-- The chosen object-history rank respects actual PO. Different threads'
waits acquire no order from their lane enumeration; equal-thread waits at
one stage are the SAME source site, so cannot form a PO edge. -/
theorem diagnostic_site_program_order (stage : Fin 2) (first last : Fin 132)
    (point actual : ProgramPoint)
    (firstLookup : diagnosticSitePoint stage first=some point)
    (lastLookup : diagnosticSitePoint stage last=some actual)
    (before : point.before actual) : first.val<last.val:=by
  have distinct : first≠last:=by
    intro same
    rw [same] at firstLookup
    have pointEq:=Option.some.inj (firstLookup.symm.trans lastLookup)
    subst actual
    exact point.before_irreflexive before
  by_contra unordered
  have backwards : last.val≤first.val:=by omega
  by_cases firstSmall : first.val<4
  · have choices : first.val=0 ∨ first.val=1 ∨ first.val=2 ∨ first.val=3:=by omega
    rcases choices with zero | one | two | three
    · exact distinct (Fin.ext (by omega))
    · by_cases lastOne : last.val=1
      · exact distinct (Fin.ext (by omega))
      have lastZero : last.val=0:=by omega
      have firstZero : first.val≠0:=by omega
      simp only [diagnosticSitePoint,firstZero,one,reduceIte] at firstLookup
      simp only [diagnosticSitePoint,lastZero,reduceIte] at lastLookup
      have pEq:=Option.some.inj firstLookup
      have qEq:=Option.some.inj lastLookup
      rw [←pEq,←qEq] at before
      have clock:=before.2
      change 13+3*stage.val<8+stage.val ∨
        (13+3*stage.val=8+stage.val ∧ (0:Nat)<0) at clock
      omega
    · simp [diagnosticSitePoint,two] at firstLookup
    · simp [diagnosticSitePoint,three] at firstLookup
  · have firstLarge : 4≤first.val:=by omega
    have pEq:=Option.some.inj (firstLookup.symm.trans (diagnosticSitePoint_large stage first firstLarge))
    by_cases lastSmall : last.val<4
    · have bounds:=diagnosticSitePoint_small stage last actual lastSmall lastLookup
      have sameThread : (geometry params).threadId (coord params (diagnosticWaitLane first))=
          (geometry params).threadId (coord params 0):=by
        simpa only [pEq] using before.1.trans bounds.1
      have sameCoord:=(geometry params).threadId_injective sameThread
      have producer : producerFlag params (coord params 0)=true:=by decide
      have clock : point.instruction=33+25*stage.val:=by
        rw [pEq,sameCoord]
        simp [waitClock,prefillSteps,producer,Nat.add_assoc]
      have phase : point.phase=0:=by rw [pEq]
      have order:=before.2
      omega
    · have lastLarge : 4≤last.val:=by omega
      have qEq:=Option.some.inj (lastLookup.symm.trans (diagnosticSitePoint_large stage last lastLarge))
      have sameThread : (geometry params).threadId (coord params (diagnosticWaitLane first))=
          (geometry params).threadId (coord params (diagnosticWaitLane last)):=by
        simpa only [pEq,qEq] using before.1
      have sameCoord:=(geometry params).threadId_injective sameThread
      have lanes:=congrArg (fun coord : ThreadCoord (geometry params)=>coord.localThread.x.val) sameCoord
      change first.val-4=last.val-4 at lanes
      exact distinct (Fin.ext (by omega))

#print axioms diagnosticBarrierSiteEvent_programPoint
#print axioms diagnosticSitePoint_large
#print axioms diagnosticSitePoint_small
#print axioms diagnostic_site_program_order
end HopperMatmul.DescriptorBootstrap
