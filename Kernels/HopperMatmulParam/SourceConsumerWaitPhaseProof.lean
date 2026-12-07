import Kernels.HopperMatmulParam.SourceCopyActualPhaseProof
import Kernels.HopperMatmulParam.SourceWaitPhaseUniquenessProof
import Kernels.HopperMatmulParam.AllSourceMatrixDataProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The actual copy-inventory log and the independently checked wait-phase
log refer to the same CTA position for each counter. Clock equality is
derived at that actual source position; parity coincidence is not used to
identify iterations. -/
theorem source_consumer_inventory_wait_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (log : List SourceIteration) (tests : SourceIterationTrace p.slices 0 log)
    (cta : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2))
    (counter : BitVec 32) (clock : Nat) (member : (counter,clock)∈log)
    (waitId waitClock : Nat)
    (waitHere : (w.graph e).event? waitId=
      some (successfulAcquireEvent p thread counter waitClock))
    (difference : waitClock+10=clock) :
    w.mbarriers.selectedPhase waitId=counter.toNat/2 := by
  have recovered:=snapshot.entry.fixed_inputs p initial profile a b pre thread
    (e.execution.oracle thread)
  have original : snapshot.entry.tripCount=p.slices:=recovered.2.2.2
  have producerRecovered:=producerSnapshot.entry.fixed_inputs p initial profile a b pre (coord p 0)
    (e.execution.oracle (coord p 0))
  have producerOriginal : producerSnapshot.entry.tripCount=p.slices:=producerRecovered.2.2.2
  have positive : 2≤producerSnapshot.entry.tripCount.toNat := by
    rw [producerOriginal]
    exact pre.atLeastTwoSlices
  have range : producerSnapshot.entry.tripCount.toNat≤2^27 := by
    rw [producerOriginal]
    exact pre_slice_bound p initial a b pre
  obtain ⟨oldLog,oldTests,oldActual,oldCta,phases⟩:=
    graph_complete_source_wait_phases_universal p profile initial a b pre e w
      constraints admitted complete admitted.instructions thread snapshot producerSnapshot positive range
  have oldTestsOriginal : SourceIterationTrace p.slices 0 oldLog := by
    simpa only [original] using oldTests
  have oldLength : oldLog.length=p.slices.toNat := by
    have length:=oldTestsOriginal.from_zero_length
    rw [max_eq_right (show 1≤p.slices.toNat by have h:=pre.atLeastTwoSlices;omega)] at length
    exact length
  have before : counter.toNat<p.slices.toNat :=
    tests.member_counter_bound (by change 0<p.slices.toNat;have h:=pre.atLeastTwoSlices;omega)
      (counter,clock) member
  have inside : counter.toNat<oldLog.length := by rw [oldLength];exact before
  let oldClock:=(oldLog[counter.toNat]'inside).2
  have oldCounter : (oldLog[counter.toNat]'inside).1=counter :=
    BitVec.eq_of_toNat_eq (oldTestsOriginal.from_zero_counter_at counter.toNat inside)
  have oldEntry : oldLog[counter.toNat]'inside=(counter,oldClock) :=
    Prod.ext oldCounter rfl
  have oldMember : (counter,oldClock)∈oldLog := by
    rw [←oldEntry]
    exact List.mem_iff_getElem?.mpr
      ⟨counter.toNat,List.getElem?_eq_getElem inside⟩
  have atOld:=annotated_cta_source_at_counter p profile initial e thread
    snapshot.entry.tripCount oldLog oldTests oldCta counter oldClock oldMember
  have atNew:=annotated_cta_source_at_counter p profile initial e thread
    p.slices log tests cta counter clock member
  have samePoint:=Option.some.inj (atOld.symm.trans atNew)
  have sameClock : oldClock=clock := congrArg
    (fun entry : ProgramPoint×BarrierUse=>entry.1.instruction) samePoint
  have chosen : (counter,clock)∈oldLog := by simpa only [sameClock] using oldMember
  exact phases counter clock chosen waitId waitClock waitHere difference

#print axioms source_consumer_inventory_wait_phase
end HopperMatmulParam
