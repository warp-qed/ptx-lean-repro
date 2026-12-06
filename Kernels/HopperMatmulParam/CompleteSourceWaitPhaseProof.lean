import Kernels.HopperMatmulParam.SourceArrivalTotalCountProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- End-to-end source/control correspondence for every actual iteration in
a Complete run: its real successful acquiring wait observes floor(g/2).
The bounds refer to the producer's actual loaded word, not a new Pre or
assumed host-parameter binding. Both refill and final-two-tile cases are
included; original same-graph constraints and arbitrary finite polls remain. -/
theorem graph_complete_source_wait_phases
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (admission : checkFoundationProgram program=.ok ())
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (positive : 2 ≤ producerSnapshot.entry.tripCount.toNat)
    (range : producerSnapshot.entry.tripCount.toNat ≤ 2^27) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (∀ iteration∈log,SourceControlIteration p initial profile thread (e.execution.oracle thread)
        snapshot.entry.tripCount (producerFlag p thread) iteration) ∧
      sourceCtaPoints false (e.execution.finalState thread).events=
        [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
          log.map (fun iteration=>sourceCtaPoint p thread iteration.2) ∧
      ∀ counter clock,(counter,clock)∈log →
        ∃ waitId instruction,
          (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter instruction) ∧
          instruction+10=clock ∧ w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  obtain ⟨log,tests,actual,cta,wgmma,arrivals⟩:=snapshot.source_control_log matrixA matrixB pre (complete thread)
  obtain ⟨producerLog,producerTests,producerActual,producerCta,producerWgmma,producerArrivals⟩:=
    producerSnapshot.source_control_log matrixA matrixB pre (complete (coord p 0))
  have final : (e.execution.finalState thread).events=snapshot.output.final.events :=
    congrArg MachineState.events snapshot.completedRun
  have producerFinal : (e.execution.finalState (coord p 0)).events=producerSnapshot.output.final.events :=
    congrArg MachineState.events producerSnapshot.completedRun
  have sourceCta : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
    rw [final];exact cta false
  have sourceProducerCta : sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
      [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
        producerLog.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2) := by
    rw [producerFinal];exact producerCta false
  have sourceProducerArrivals : sourceArrivals (e.execution.finalState (coord p 0)).events=
      (if producerFlag p (coord p 0) then [sourceArrivalAt p (coord p 0) 0 13,sourceArrivalAt p (coord p 0) 1 16] else [])++
        producerLog.flatMap (fun iteration=>refillArrivalLog p (coord p 0) producerSnapshot.entry.tripCount
          (producerFlag p (coord p 0)) (iteration.1,iteration.2+6)) := by
    rw [producerFinal];exact producerArrivals
  have agree:=graph_loaded_trip_counts_agree p profile initial matrixA matrixB pre e w constraints complete admission
    thread (coord p 0) snapshot producerSnapshot positive
  have producerLength : producerLog.length=producerSnapshot.entry.tripCount.toNat := by
    rw [producerTests.from_zero_length]
    omega
  have sourceLength : log.length=producerSnapshot.entry.tripCount.toNat := by
    rw [tests.from_zero_length,agree]
    omega
  have producer : producerFlag p (coord p 0)=true := by
    apply (producer_iff_thread_zero p (coord p 0)).mpr
    rfl
  refine ⟨log,tests,actual,sourceCta,?_⟩
  intro counter clock member
  obtain ⟨ordinal,here⟩:=List.mem_iff_getElem?.mp member
  have bound:=(List.getElem?_eq_some_iff.mp here).1
  have item:=(List.getElem?_eq_some_iff.mp here).2
  have counterIndex:=tests.from_zero_counter_at ordinal bound
  rw [item] at counterIndex
  change counter.toNat=ordinal at counterIndex
  have inside : counter.toNat<producerSnapshot.entry.tripCount.toNat := by
    rw [counterIndex]
    rwa [sourceLength] at bound
  by_cases active : refillFlag counter producerSnapshot.entry.tripCount=true
  · have producerBound : counter.toNat<producerLog.length:=by rw [producerLength];exact inside
    let producerIteration:=producerLog[counter.toNat]'producerBound
    have producerCounter : producerIteration.1.toNat=counter.toNat :=
      producerTests.from_zero_counter_at counter.toNat producerBound
    have counterEq : producerIteration.1=counter:=BitVec.eq_of_toNat_eq producerCounter
    have pairEq : producerIteration=(counter,producerIteration.2):=Prod.ext counterEq rfl
    have producerMember : (counter,producerIteration.2)∈producerLog := by
      rw [←pairEq]
      exact List.getElem_mem producerBound
    obtain ⟨waitId,instruction,refill,waitHere,difference,refillHere,before,upper⟩:=
      graph_annotated_refilled_wait_phase_upper_bound p profile initial matrixA matrixB pre e w constraints admitted complete
        admission thread snapshot.entry.tripCount producerSnapshot.entry.tripCount log producerLog tests
        producerTests sourceCta sourceProducerCta sourceProducerArrivals counter clock producerIteration.2
        member producerMember (actual (counter,clock) member) (by simp [producer,active]) positive range
    have lower:=graph_annotated_source_wait_phase_lower_bound p profile initial matrixA matrixB pre e w constraints admitted
      complete admission thread snapshot.entry.tripCount log tests actual sourceCta
      counter clock member waitId instruction waitHere difference
    exact ⟨waitId,instruction,waitHere,difference,Nat.le_antisymm upper lower⟩
  · have last : producerSnapshot.entry.tripCount.toNat ≤ counter.toNat+2 := by
      by_contra earlier
      have more : counter.toNat+2<producerSnapshot.entry.tripCount.toNat:=by omega
      exact active ((refill_continues_nat counter producerSnapshot.entry.tripCount range inside).mpr more)
    obtain ⟨waitId,instruction,waitHere,waitRecord,difference⟩:=
      SourceControlIteration.successful_wait_graph p profile initial e w admitted complete thread
        snapshot.entry.tripCount (producerFlag p thread) (counter,clock) (actual (counter,clock) member)
    obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers waitId
      (successfulAcquireRecord p thread counter) waitRecord
    have upper:=graph_last_tiles_wait_phase_upper_bound p profile initial matrixA matrixB pre e w constraints complete admission
      producerSnapshot positive range thread counter inside last waitId object index position waitRecord
    have lower:=graph_annotated_source_wait_phase_lower_bound p profile initial matrixA matrixB pre e w constraints admitted
      complete admission thread snapshot.entry.tripCount log tests actual sourceCta
      counter clock member waitId instruction waitHere difference
    exact ⟨waitId,instruction,waitHere,difference,Nat.le_antisymm upper lower⟩

#print axioms graph_complete_source_wait_phases
end HopperMatmulParam
