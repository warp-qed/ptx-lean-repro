import Kernels.HopperMatmulParam.SourceArrivalClockProof
import Kernels.HopperMatmulParam.SourceArrivalOutputProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def SourceArrivalBefore (first second : ProgramPoint×MBarrierRecord) : Prop :=
  first.1.instruction < second.1.instruction

theorem refill_arrival_log_filterMap (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration) :
    log.flatMap (refillArrivalLog p thread tripCount true)=
      log.filterMap (fun iteration=>if refillFlag iteration.1 tripCount then
        some (sourceArrivalAt p thread (stageIndex iteration.1) iteration.2) else none) := by
  induction log with
  | nil=>rfl
  | cons iteration rest ih=>
    cases flag : refillFlag iteration.1 tripCount <;>
      simp [refillArrivalLog,flag,ih]

theorem refill_arrival_log_ordered (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration)
    (ordered : log.Pairwise (fun first second=>first.2 < second.2)) :
    (log.flatMap (refillArrivalLog p thread tripCount true)).Pairwise SourceArrivalBefore := by
  rw [refill_arrival_log_filterMap]
  apply ordered.filterMap
  intro first second before a firstHere b secondHere
  split at firstHere <;> try cases firstHere
  split at secondHere <;> try cases secondHere
  exact before

theorem refill_arrival_log_lower (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration) (lower : Nat)
    (bounds : ∀ iteration∈log,lower ≤ iteration.2)
    (arrival : ProgramPoint×MBarrierRecord)
    (member : arrival∈log.flatMap (refillArrivalLog p thread tripCount true)) :
    lower ≤ arrival.1.instruction := by
  obtain ⟨iteration,here,emitted⟩:=List.mem_flatMap.mp member
  have bound:=bounds iteration here
  cases flag : refillFlag iteration.1 tripCount
  · simp [refillArrivalLog,flag] at emitted
  · have equal : arrival=sourceArrivalAt p thread (stageIndex iteration.1) iteration.2 := by
      simpa [refillArrivalLog,flag] using emitted
    rw [equal]
    exact bound

/-- Actual source arrivals are strictly chronological, even when T or other
loaded inputs are not known to equal intended launch parameters. The proof
uses actual run clocks and preserves every polling/refill iteration. -/
theorem RawExecutionSnapshot.source_arrivals_ordered
    {p : Params} {initial : InitialMemory} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (admission : checkFoundationProgram program=.ok ())
    (producer : producerFlag p thread=true) :
    (sourceArrivals snapshot.output.final.events).Pairwise SourceArrivalBefore := by
  obtain ⟨log,tests,ordered,lower,loop⟩:=snapshot.loopTrace.ordered_source_arrival_log admission
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  have events : sourceArrivals snapshot.output.final.events=
      [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16]++
        log.flatMap (refillArrivalLog p thread snapshot.entry.tripCount true) := by
    change sourceArrivals (exitState p thread snapshot.output.written).events=_
    rw [source_arrivals_exit,snapshot.output.trace.source_arrivals,address,loop,
      snapshot.entry.source_arrivals matrixA matrixB pre steps complete,producer]
    rfl
  rw [events]
  apply List.pairwise_append.mpr
  refine ⟨by simp [SourceArrivalBefore,sourceArrivalAt],refill_arrival_log_ordered p thread _ log ordered,?_⟩
  intro first firstMember second secondMember
  have bound:=refill_arrival_log_lower p thread snapshot.entry.tripCount log
    (prefillSteps p thread+6+1) lower second secondMember
  have afterPrefill : 25 ≤ second.1.instruction := by
    simpa [prefillSteps,producer] using bound
  simp only [List.mem_cons,List.not_mem_nil,or_false] at firstMember
  rcases firstMember with rfl | rfl <;>
    change _ < second.1.instruction <;> dsimp [sourceArrivalAt] <;> omega

theorem complete_thread_source_arrivals_ordered (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (admission : checkFoundationProgram program=.ok ()) :
    (sourceArrivals (runState p profile initial thread O steps).events).Pairwise SourceArrivalBefore := by
  cases flag : producerFlag p thread
  · rw [complete_nonproducer_has_no_arrivals p profile initial matrixA matrixB pre thread O steps complete flag]
    exact List.Pairwise.nil
  · obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread O steps complete
    rw [snapshot.completedRun]
    exact snapshot.source_arrivals_ordered matrixA matrixB pre complete admission flag

#print axioms refill_arrival_log_filterMap
#print axioms refill_arrival_log_ordered
#print axioms refill_arrival_log_lower
#print axioms RawExecutionSnapshot.source_arrivals_ordered
#print axioms complete_thread_source_arrivals_ordered
end HopperMatmulParam
