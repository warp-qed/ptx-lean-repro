import Kernels.HopperMatmul.DescriptorBootstrapWitnessCtaBaseProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem diagnostic_cta_arrival_exists (mbarriers : MBarrierMatching)
    (thread : ThreadCoord (geometry params)) (generation : Fin 3) :
    ∃ id,((diagnosticWitness e mbarriers).graph e).barrierArrival? id=
        some (diagnosticCtaPoint thread generation,⟨0,none,true⟩) ∧
      (diagnosticWitness e mbarriers).barriers.generation id=generation.val:=by
  have member:=(diagnostic_cta_source_member profile initial a b pre answers two tail e same thread false _ _).mpr
    ⟨generation,rfl,rfl⟩
  obtain ⟨id,found⟩:=source_cta_point_has_graph_arrival params profile initial e (diagnosticWitness e mbarriers)
    thread _ _ member
  obtain ⟨event,here,origin,kind⟩:=((diagnosticWitness e mbarriers).graph e).arrival_info id _ _ found
  have pointHere : (diagnosticGraph e).programPoint id=some (diagnosticCtaPoint thread generation):=by
    change ((diagnosticWitness e mbarriers).graph e).programPoint id=_
    simp [ExecutionGraph.programPoint,here,Event.programPoint,origin,EventOrigin.programPoint]
  exact ⟨id,found,diagnosticCtaMatching_at_point _ id _ thread generation pointHere rfl⟩

theorem diagnostic_cta_paired_returns (mbarriers : MBarrierMatching) :
    ((diagnosticWitness e mbarriers).graph e).PairedBarrierReturns (diagnosticWitness e mbarriers).barriers:=by
  intro ret point use found
  obtain ⟨thread,generation,normalized,slot,phase,useEq,retGeneration⟩:=
    diagnostic_cta_return_data profile initial a b pre answers two tail e same mbarriers ret point use found
  obtain ⟨arrival,arrivalHere,arrivalGeneration⟩:=
    diagnostic_cta_arrival_exists profile initial a b pre answers two tail e same mbarriers thread generation
  refine ⟨slot,phase,arrival,?_,arrivalGeneration.trans retGeneration.symm⟩
  rw [normalized,useEq]
  exact arrivalHere

/-- All six original full-CTA protocol obligations for the SAME selected
graph and matching. Actual source points establish presence and pairing;
clock-to-generation facts are checked against each of the three invocations. -/
theorem diagnosticWitness_cta_rules (mbarriers : MBarrierMatching) :
    ((diagnosticWitness e mbarriers).graph e).FullCTABarrierRules
      (geometry params) (diagnosticWitness e mbarriers).barriers:=by
  have complete : e.execution.Complete:=by rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  have unique:=diagnosticWitness_program_points e complete mbarriers
  have paired:=diagnostic_cta_paired_returns profile initial a b pre answers two tail e same mbarriers
  refine ⟨?_,?_,?_,?_,?_,paired⟩
  · intro id point use found
    obtain ⟨thread,generation,equal,useEq,genEq⟩:=
      diagnostic_cta_arrival_data profile initial a b pre answers two tail e same mbarriers id point use found
    rw [useEq]
    decide
  · intro ret point use found
    obtain ⟨slot,phase,arrival,arrivalHere,generation⟩:=paired ret point use found
    refine ⟨arrival,⟨⟨point.thread,point.instruction,0,0⟩,use,arrivalHere,rfl,rfl,generation⟩,?_⟩
    obtain ⟨arrivalEvent,ha,oa,ka⟩:=((diagnosticWitness e mbarriers).graph e).arrival_info arrival _ _ arrivalHere
    obtain ⟨returnEvent,hr,orr,kr⟩:=((diagnosticWitness e mbarriers).graph e).return_info ret point use found
    refine ⟨⟨point.thread,point.instruction,0,0⟩,point,?_,?_,?_⟩
    · simp [ExecutionGraph.programPoint,ha,Event.programPoint,oa,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hr,Event.programPoint,orr,EventOrigin.programPoint]
    · exact ⟨rfl,Or.inr ⟨rfl,by change 0<point.phase;omega⟩⟩
  · intro first last point actual useA useB foundA foundB sameThread sameResource sameGeneration
    obtain ⟨threadA,generationA,pointEq,useEq,generationEq⟩:=
      diagnostic_cta_arrival_data profile initial a b pre answers two tail e same mbarriers first point useA foundA
    obtain ⟨threadB,generationB,actualEq,useBEq,generationBEq⟩:=
      diagnostic_cta_arrival_data profile initial a b pre answers two tail e same mbarriers last actual useB foundB
    have sameCoord : threadA=threadB:=(geometry params).threadId_injective (by
      simpa only [pointEq,actualEq,diagnosticCtaPoint_thread] using sameThread)
    have sameGen : generationA=generationB:=Fin.ext (by omega)
    have pointSame : point=actual:=by rw [pointEq,actualEq,sameCoord,sameGen]
    obtain ⟨eventA,ha,oa,ka⟩:=((diagnosticWitness e mbarriers).graph e).arrival_info first point useA foundA
    obtain ⟨eventB,hb,ob,kb⟩:=((diagnosticWitness e mbarriers).graph e).arrival_info last actual useB foundB
    apply unique first last point
    · simp [ExecutionGraph.programPoint,ha,Event.programPoint,oa,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hb,Event.programPoint,ob,EventOrigin.programPoint,←pointSame]
  · intro first last point actual useA useB foundA foundB sameThread sameResource before
    obtain ⟨threadA,generationA,pointEq,useEq,generationEq⟩:=
      diagnostic_cta_arrival_data profile initial a b pre answers two tail e same mbarriers first point useA foundA
    obtain ⟨threadB,generationB,actualEq,useBEq,generationBEq⟩:=
      diagnostic_cta_arrival_data profile initial a b pre answers two tail e same mbarriers last actual useB foundB
    have sameCoord : threadA=threadB:=(geometry params).threadId_injective (by
      simpa only [pointEq,actualEq,diagnosticCtaPoint_thread] using sameThread)
    obtain ⟨eventA,ha,oa,ka⟩:=((diagnosticWitness e mbarriers).graph e).arrival_info first point useA foundA
    obtain ⟨eventB,hb,ob,kb⟩:=((diagnosticWitness e mbarriers).graph e).arrival_info last actual useB foundB
    obtain ⟨p,q,hp,hq,pq⟩:=before
    have pEq : p=point:=Option.some.inj (hp.symm.trans (by
      simp [ExecutionGraph.programPoint,ha,Event.programPoint,oa,EventOrigin.programPoint]))
    have qEq : q=actual:=Option.some.inj (hq.symm.trans (by
      simp [ExecutionGraph.programPoint,hb,Event.programPoint,ob,EventOrigin.programPoint]))
    rw [pEq,qEq,pointEq,actualEq,←sameCoord] at pq
    have clockLt : (diagnosticCtaPoint threadA generationA).instruction<
        (diagnosticCtaPoint threadA generationB).instruction:=by
      rcases pq.2 with direct | ⟨clock,samePhase⟩
      · exact direct
      · change (0:Nat)<0 at samePhase;omega
    have genLt:=(diagnosticCtaPoint_clock_order threadA generationA generationB).mp clockLt
    omega
  · intro ret point use found full thread member sameCta
    obtain ⟨emitter,generation,normalized,slot,phase,useEq,retGeneration⟩:=
      diagnostic_cta_return_data profile initial a b pre answers two tail e same mbarriers ret point use found
    obtain ⟨coord,coordHere,coordEq⟩:=List.mem_map.mp member
    obtain ⟨arrival,arrivalHere,generationEq⟩:=
      diagnostic_cta_arrival_exists profile initial a b pre answers two tail e same mbarriers coord generation
    apply Or.inl
    refine ⟨arrival,diagnosticCtaPoint coord generation,⟨0,none,true⟩,arrivalHere,?_,?_,generationEq.trans retGeneration.symm⟩
    · exact coordEq
    · rw [useEq]
end Actual
#print axioms diagnostic_cta_arrival_exists
#print axioms diagnostic_cta_paired_returns
#print axioms diagnosticWitness_cta_rules
end HopperMatmul.DescriptorBootstrap
