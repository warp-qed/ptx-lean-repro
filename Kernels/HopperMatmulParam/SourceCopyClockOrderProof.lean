import Kernels.HopperMatmulParam.SourceCopyWaitPhaseProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The source's actual CTA projection orders clocks in the SAME inventory
log. This is per-thread program provenance, not a global SC schedule. -/
theorem source_inventory_clocks_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (log : List SourceIteration)
    (cta : sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
      [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
        log.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2)) :
    log.Pairwise (fun first second=>first.2<second.2) := by
  have ordered:=complete_thread_source_cta_points_ordered p profile initial a b pre
    (coord p 0) (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0))
    (complete (coord p 0)) admitted.instructions false
  change (sourceCtaPoints false (e.execution.finalState (coord p 0)).events).Pairwise
    (fun first second=>first.1.instruction<second.1.instruction) at ordered
  rw [cta] at ordered
  have tail:=(List.pairwise_append.mp ordered).2.1
  have lifted:=List.pairwise_map.mp tail
  exact lifted

theorem SourceIterationTrace.ordered_member_clocks
    {tripCount : BitVec 32} {log : List SourceIteration}
    (tests : SourceIterationTrace tripCount 0 log)
    (ordered : log.Pairwise (fun first second=>first.2<second.2))
    (first last : BitVec 32) (firstClock lastClock : Nat)
    (firstMember : (first,firstClock)∈log) (lastMember : (last,lastClock)∈log)
    (before : first.toNat≤last.toNat) : firstClock≤lastClock := by
  obtain ⟨firstIndex,firstHere⟩:=List.mem_iff_getElem?.mp firstMember
  obtain ⟨lastIndex,lastHere⟩:=List.mem_iff_getElem?.mp lastMember
  obtain ⟨firstBound,firstValue⟩:=List.getElem?_eq_some_iff.mp firstHere
  obtain ⟨lastBound,lastValue⟩:=List.getElem?_eq_some_iff.mp lastHere
  have firstCounter:=tests.from_zero_counter_at firstIndex firstBound
  have lastCounter:=tests.from_zero_counter_at lastIndex lastBound
  rw [firstValue] at firstCounter
  rw [lastValue] at lastCounter
  change first.toNat=firstIndex at firstCounter
  change last.toNat=lastIndex at lastCounter
  have indexOrder : firstIndex≤lastIndex := by omega
  rcases Nat.eq_or_lt_of_le indexOrder with equal | smaller
  · rw [←equal] at lastHere
    have same:=Option.some.inj (firstHere.symm.trans lastHere)
    have clocks:=congrArg Prod.snd same
    exact Nat.le_of_eq clocks
  · have clocks:=ordered.rel_getElem_of_lt firstBound lastBound smaller
    rw [firstValue,lastValue] at clocks
    exact Nat.le_of_lt clocks

/-- Any earlier/equal source iteration's successful producer wait is before
the actual TMA issue in this refill. Polling length remains arbitrary. -/
theorem source_inventory_wait_before_refill_issue
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (tripCount : BitVec 32) (log : List SourceIteration)
    (tests : SourceIterationTrace tripCount 0 log)
    (ordered : log.Pairwise (fun first second=>first.2<second.2))
    (earlier counter : BitVec 32) (earlierClock ctaClock : Nat)
    (earlierMember : (earlier,earlierClock)∈log) (refillMember : (counter,ctaClock)∈log)
    (counterOrder : earlier.toNat≤counter.toNat)
    (role : Fin 2) (waitId waitClock issue issueClock : Nat)
    (waitHere : (w.graph e).event? waitId=
      some (successfulAcquireEvent p (coord p 0) earlier waitClock))
    (waitDifference : waitClock+10=earlierClock)
    (issuePoint : (w.graph e).programPoint issue=
      some ⟨(geometry p).threadId (coord p 0),issueClock,0,0⟩)
    (issueDifference : issueClock=ctaClock+7+role.val) :
    (w.graph e).po waitId issue := by
  have clocks:=tests.ordered_member_clocks ordered earlier counter earlierClock ctaClock
    earlierMember refillMember counterOrder
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),waitClock,0,0⟩
  have waitPoint:=(w.graph e).program_point_of_event waitId
    (successfulAcquireEvent p (coord p 0) earlier waitClock) point waitHere rfl
  exact (w.graph e).po_of_instruction_lt _ _ _ _ waitPoint issuePoint rfl (by
    change waitClock < issueClock
    omega)

#print axioms source_inventory_clocks_ordered
#print axioms SourceIterationTrace.ordered_member_clocks
#print axioms source_inventory_wait_before_refill_issue
end HopperMatmulParam
