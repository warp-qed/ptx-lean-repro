import Common.Proof.Relations.CausalityOrderingEvidence
import Kernels.HopperMatmulParam.CtaCollectiveSourceOrderProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem graph_cta_generations_at_same_source_ordinal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p)) (ordinal : Nat)
    (pointA pointB : ProgramPoint) (useA useB : BarrierUse)
    (hereA : (sourceCtaPoints false (e.execution.finalState first).events)[ordinal]?=some (pointA,useA))
    (hereB : (sourceCtaPoints false (e.execution.finalState second).events)[ordinal]?=some (pointB,useB)) :
    ctaPointGeneration (w.graph e) w.barriers pointA=
      ctaPointGeneration (w.graph e) w.barriers pointB := by
  have equal:=congrArg (fun generations : List Nat=>generations[ordinal]?)
    (graph_thread_cta_generation_lists_equal p profile initial matrixA matrixB pre e w constraints complete admission first second)
  simp only [threadCtaGenerations,List.getElem?_map,hereA,hereB,Option.map_some] at equal
  exact Option.some.inj equal

/-- The same actual source invocation ordinal gives an original barrierSW
edge from the first thread's arrival to the second thread's return. No
WGMMA participation edge is substituted for this CTA synchronization. -/
theorem graph_cta_same_source_ordinal_synchronizes
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p)) (ordinal : Nat)
    (pointA pointB : ProgramPoint) (useA useB : BarrierUse)
    (hereA : (sourceCtaPoints false (e.execution.finalState first).events)[ordinal]?=some (pointA,useA))
    (hereB : (sourceCtaPoints false (e.execution.finalState second).events)[ordinal]?=some (pointB,useB)) :
    ∃ arrival ret actual,(w.graph e).barrierArrival? arrival=some (pointA,useA) ∧
      (w.graph e).barrierReturn? ret=some (actual,useB) ∧
      ⟨actual.thread,actual.instruction,0,0⟩=pointB ∧ (w.graph e).barrierSW w.barriers arrival ret := by
  have memberA:=List.mem_iff_getElem?.mpr ⟨ordinal,hereA⟩
  have memberB:=List.mem_iff_getElem?.mpr ⟨ordinal,hereB⟩
  obtain ⟨arrival,arrivalHere⟩:=source_cta_point_has_graph_arrival p profile initial e w
    first pointA useA memberA
  obtain ⟨ret,actual,returnHere,normalized,sameReturn⟩:=source_cta_point_has_same_generation_return
    p profile initial matrixA matrixB pre e w constraints complete second pointB useB memberB
  have sameOrdinal:=graph_cta_generations_at_same_source_ordinal p profile initial matrixA matrixB pre e w
    constraints complete admission first second ordinal pointA pointB useA useB hereA hereB
  have sameGeneration : w.barriers.generation arrival=w.barriers.generation ret :=
    (cta_point_generation_of_arrival (w.graph e) w.barriers constraints.programPoints
      arrival pointA useA arrivalHere).symm.trans (sameOrdinal.trans sameReturn.symm)
  have metadataA:=complete_source_cta_metadata p profile initial matrixA matrixB pre first (e.execution.oracle first)
    (e.execution.steps first) (complete first) false pointA useA memberA
  have metadataB:=complete_source_cta_metadata p profile initial matrixA matrixB pre second (e.execution.oracle second)
    (e.execution.steps second) (complete second) false pointB useB memberB
  have actualThread : actual.thread=(geometry p).threadId second :=
    (congrArg ProgramPoint.thread normalized).trans metadataB.1
  obtain ⟨arrivalEvent,arrEventHere,arrOrigin,arrKind⟩:=(w.graph e).arrival_info arrival pointA useA arrivalHere
  obtain ⟨returnEvent,retEventHere,retOrigin,retKind⟩:=(w.graph e).return_info ret actual useB returnHere
  refine ⟨arrival,ret,actual,arrivalHere,returnHere,normalized,?_⟩
  exact ⟨arrivalEvent,returnEvent,pointA,actual,useA,useB,arrEventHere,retEventHere,arrOrigin,retOrigin,
    arrKind,retKind,by rw [metadataA.1,actualThread,thread_cta,thread_cta],
    by rw [metadataA.2.2.2,metadataB.2.2.2],sameGeneration⟩

/-- The iteration's actual counter identifies its source CTA ordinal plus
one; ordinal zero is the initial prefill barrier. T=0/1 is retained. -/
theorem annotated_cta_source_at_counter
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration)
    (trace : SourceIterationTrace tripCount 0 log)
    (events : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2))
    (counter : BitVec 32) (instruction : Nat) (member : (counter,instruction)∈log) :
    (sourceCtaPoints false (e.execution.finalState thread).events)[counter.toNat+1]?=
      some (sourceCtaPoint p thread instruction) := by
  obtain ⟨index,here⟩:=List.mem_iff_getElem?.mp member
  have bound:=(List.getElem?_eq_some_iff.mp here).1
  have item:=(List.getElem?_eq_some_iff.mp here).2
  have counterIndex:=trace.from_zero_counter_at index bound
  rw [item] at counterIndex
  rw [events,counterIndex,List.singleton_append,List.getElem?_cons_succ,List.getElem?_map,here]
  rfl

#print axioms graph_cta_generations_at_same_source_ordinal
#print axioms graph_cta_same_source_ordinal_synchronizes
#print axioms annotated_cta_source_at_counter
end HopperMatmulParam
