import Kernels.HopperMatmulParam.SourceWaitPhaseUpperBoundProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Actual successive same-buffer waits must advance primary phases because
the source counter changes requested parity every other iteration. This
lower bound uses no host-parameter value or future-refill assumption. -/
theorem graph_joint_source_wait_phase_lower_bound
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (log : List SourceIteration)
    (tests : SourceIterationTrace tripCount 0 log)
    (actual : ∀ iteration∈log,SourceControlIteration p initial profile thread (e.execution.oracle thread)
      tripCount (producerFlag p thread) iteration)
    (events : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2)) :
    ∀ ordinal (bound : ordinal<log.length) waitId instruction,
      (w.graph e).event? waitId=some
        (successfulAcquireEvent p thread (log[ordinal]'bound).1 instruction) →
      instruction+10=(log[ordinal]'bound).2 →
      ordinal/2 ≤ w.mbarriers.selectedPhase waitId := by
  intro ordinal
  induction ordinal using Nat.strong_induction_on with
  | h ordinal ih=>
    intro bound waitId instruction waitHere clock
    by_cases base : ordinal<2
    · have zero : ordinal/2=0:=by omega
      omega
    · let previous:=ordinal-2
      have previousLess : previous<ordinal:=by dsimp [previous];omega
      have previousBound : previous<log.length:=by omega
      let before:=log[previous]'previousBound
      let current:=log[ordinal]'bound
      have beforeMember : before∈log:=List.getElem_mem previousBound
      obtain ⟨previousWait,previousClock,previousHere,previousRecord,previousDifference⟩:=
        SourceControlIteration.successful_wait_graph p profile initial e w admitted complete
          thread tripCount (producerFlag p thread) before (actual before beforeMember)
      have lower:=ih previous previousLess previousBound previousWait previousClock previousHere previousDifference
      have previousCounter:=tests.from_zero_counter_at previous previousBound
      have currentCounter:=tests.from_zero_counter_at ordinal bound
      change before.1.toNat=previous at previousCounter
      change current.1.toNat=ordinal at currentCounter
      have ordered:=complete_thread_source_cta_points_ordered p profile initial matrixA matrixB pre thread
        (e.execution.oracle thread) (e.execution.steps thread) (complete thread) admission false
      change (sourceCtaPoints false (e.execution.finalState thread).events).Pairwise _ at ordered
      rw [events,List.singleton_append] at ordered
      have tailOrder:=ordered.tail
      have sourceBefore:=(List.pairwise_iff_getElem.mp tailOrder) previous ordinal
        (by simpa using previousBound) (by simpa using bound) previousLess
      have clocks : before.2<current.2 := by
        simpa only [List.tail_cons,List.getElem_map,sourceCtaPoint] using sourceBefore
      let currentPoint : ProgramPoint:=⟨(geometry p).threadId thread,instruction,0,0⟩
      let previousPoint : ProgramPoint:=⟨(geometry p).threadId thread,previousClock,0,0⟩
      have pointHere:=(w.graph e).program_point_of_event waitId
        (successfulAcquireEvent p thread current.1 instruction) currentPoint waitHere rfl
      have beforeHere:=(w.graph e).program_point_of_event previousWait
        (successfulAcquireEvent p thread before.1 previousClock) previousPoint previousHere rfl
      have po : (w.graph e).po previousWait waitId :=
        (w.graph e).po_of_instruction_lt _ _ _ _ beforeHere pointHere rfl (by
          change previousClock < instruction
          change previousClock+10=before.2 at previousDifference
          change instruction+10=current.2 at clock
          have orderedClocks:=clocks
          omega)
      have currentRecord : (w.graph e).mbarrier? waitId=some (successfulAcquireRecord p thread current.1) := by
        simp [ExecutionGraph.mbarrier?,waitHere,successfulAcquireEvent,current]
      obtain ⟨object,waitIndex,layout,position⟩:=
        constraints.mbarriers.covers waitId (successfulAcquireRecord p thread current.1) currentRecord
      obtain ⟨previousObject,previousIndex,previousLayout,previousPosition⟩:=
        constraints.mbarriers.covers previousWait (successfulAcquireRecord p thread before.1) previousRecord
      have stages : stageIndex before.1=stageIndex current.1 := by
        apply Fin.ext
        change before.1.toNat%2=current.1.toNat%2
        rw [previousCounter,currentCounter]
        dsimp [previous]
        omega
      change (w.graph e).layout (objectAddress p thread (stageIndex current.1))=some object at layout
      change (w.graph e).layout (objectAddress p thread (stageIndex before.1))=some previousObject at previousLayout
      rw [stages] at previousLayout
      have objects : previousObject=object:=Option.some.inj (previousLayout.symm.trans layout)
      rw [objects] at previousPosition
      have different : (phaseWord before.1).toNat%2≠(phaseWord current.1).toNat%2 := by
        rw [phase_word_nat,phase_word_nat,previousCounter,currentCounter]
        dsimp [previous]
        omega
      have advance:=graph_source_ordered_successful_parity_waits_advance p profile initial matrixA matrixB pre e w
        constraints complete object previousIndex waitIndex previousWait waitId
        (successfulAcquireRecord p thread before.1) (successfulAcquireRecord p thread current.1)
        (phaseWord before.1) (phaseWord current.1) previousPosition position previousRecord currentRecord
        rfl rfl different po
      dsimp [previous] at lower
      omega

#print axioms graph_joint_source_wait_phase_lower_bound

/-- Membership of the actual joint log converts the ordinal lower bound to
the actual 32-bit source counter, without a host-parameter assumption. -/
theorem graph_annotated_source_wait_phase_lower_bound
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32) (log : List SourceIteration)
    (tests : SourceIterationTrace tripCount 0 log)
    (actual : ∀ iteration∈log,SourceControlIteration p initial profile thread (e.execution.oracle thread)
      tripCount (producerFlag p thread) iteration)
    (events : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2))
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈log)
    (waitId instruction : Nat)
    (found : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter instruction))
    (difference : instruction+10=clock) :
    counter.toNat/2 ≤ w.mbarriers.selectedPhase waitId := by
  obtain ⟨ordinal,here⟩:=List.mem_iff_getElem?.mp member
  have bound:=(List.getElem?_eq_some_iff.mp here).1
  have item:=(List.getElem?_eq_some_iff.mp here).2
  have counterIndex:=tests.from_zero_counter_at ordinal bound
  rw [item] at counterIndex
  have lower:=graph_joint_source_wait_phase_lower_bound p profile initial matrixA matrixB pre e w constraints admitted complete
    admission thread tripCount log tests actual events ordinal bound waitId instruction
      (by simpa only [item] using found) (by simpa only [item] using difference)
  simpa only [counterIndex] using lower

#print axioms graph_annotated_source_wait_phase_lower_bound
end HopperMatmulParam
