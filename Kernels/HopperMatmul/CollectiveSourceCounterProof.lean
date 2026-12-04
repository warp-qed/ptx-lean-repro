import Kernels.HopperMatmul.CollectiveSourceOrdinalProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- An annotation from the real complete source log identifies the
instruction's ordinal with the actual loop counter, including T=0/1. -/
theorem annotated_wgmma_source_ordinal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (log : List SourceIteration)
    (trace : SourceIterationTrace tripCount 0 log)
    (events : sourceWgmmaPoints (e.execution.finalState thread).events=log.map (sourceComputePoint p thread))
    (counter : BitVec 32) (instruction : Nat) (member : (counter,instruction)∈log) :
    sourceWgmmaOrdinal p profile initial e thread (sourceComputePoint p thread (counter,instruction))=
      counter.toNat := by
  obtain ⟨index,here⟩:=List.mem_iff_getElem?.mp member
  have indexBound:=(List.getElem?_eq_some_iff.mp here).1
  have item:=(List.getElem?_eq_some_iff.mp here).2
  have counterIndex:=trace.from_zero_counter_at index indexBound
  rw [item] at counterIndex
  let points:=sourceWgmmaPoints (e.execution.finalState thread).events
  let point:=sourceComputePoint p thread (counter,instruction)
  have sourceHere : points[index]?=some point := by
    change (sourceWgmmaPoints (e.execution.finalState thread).events)[index]?=_
    rw [events,List.getElem?_map,here]
    rfl
  have inSource : point∈points := List.mem_iff_getElem?.mpr ⟨index,sourceHere⟩
  have bound : points.idxOf point < points.length := List.idxOf_lt_length_of_mem inSource
  have ordinalHere : points[points.idxOf point]?=some point := by
    rw [List.getElem?_eq_getElem bound,List.getElem_idxOf bound]
  have ordered:=complete_thread_source_wgmma_points_ordered p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) admission
  have nodup : points.Nodup := by
    apply ordered.imp
    intro first second before equal
    subst second
    exact (Nat.lt_irrefl _) before
  have ordinal:=nodup.eq_of_getElem?_eq bound (ordinalHere.trans sourceHere.symm)
  change points.idxOf point=counter.toNat
  exact ordinal.trans counterIndex.symm

/-- Matched real WGMMA generations refer to the same actual source counter,
rather than merely equal buffer parity or descriptor bits. All log/source
identities are derived by the complete-run normalization and retained here
explicitly; no such identity is added to Pre or Consistent. -/
theorem graph_same_generation_source_counters_equal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (first second : ThreadCoord (geometry p))
    (tripA tripB : BitVec 32) (logA logB : List SourceIteration)
    (traceA : SourceIterationTrace tripA 0 logA) (traceB : SourceIterationTrace tripB 0 logB)
    (eventsA : sourceWgmmaPoints (e.execution.finalState first).events=logA.map (sourceComputePoint p first))
    (eventsB : sourceWgmmaPoints (e.execution.finalState second).events=logB.map (sourceComputePoint p second))
    (counterA counterB : BitVec 32) (clockA clockB : Nat)
    (memberA : (counterA,clockA)∈logA) (memberB : (counterB,clockB)∈logB)
    (a b : Nat) (n m : WgmmaN) (ra : WgmmaIssueRecord n) (rb : WgmmaIssueRecord m)
    (foundA : (w.graph e).wgmmaIssue? a=some
      (sourceComputePoint p first (counterA,clockA),⟨n,ra⟩))
    (foundB : (w.graph e).wgmmaIssue? b=some
      (sourceComputePoint p second (counterB,clockB),⟨m,rb⟩))
    (sameGeneration : w.wgmma.generation a=w.wgmma.generation b) :
    counterA=counterB := by
  have ordinals:=graph_same_generation_source_ordinals_equal p profile initial e w constraints complete admission
    first second a b _ _ n m ra rb foundA foundB rfl rfl sameGeneration
  have firstOrdinal:=annotated_wgmma_source_ordinal p profile initial e complete admission
    first tripA logA traceA eventsA counterA clockA memberA
  have secondOrdinal:=annotated_wgmma_source_ordinal p profile initial e complete admission
    second tripB logB traceB eventsB counterB clockB memberB
  apply BitVec.eq_of_toNat_eq
  exact firstOrdinal.symm.trans (ordinals.trans secondOrdinal)

#print axioms annotated_wgmma_source_ordinal
#print axioms graph_same_generation_source_counters_equal
end HopperMatmul
