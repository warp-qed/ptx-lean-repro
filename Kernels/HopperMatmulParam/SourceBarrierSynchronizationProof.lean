import Kernels.HopperMatmulParam.ArrivalWaitPhaseOrderProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Actual source release and acquire mbarrier events are mutually in scope:
every launched thread is in this one CTA, and both records use the generic
proxy. Neither memory-value laws nor a desired ordering is assumed. -/
theorem source_release_successful_wait_strong
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (arrival waitId arrivalClock waitClock : Nat)
    (arrivalHere : (w.graph e).event? arrival=some
      ⟨.program (sourceArrivalAt p (coord p 0) (stageIndex counter) arrivalClock).1,
        .mbarrier (sourceArrivalAt p (coord p 0) (stageIndex counter) arrivalClock).2⟩)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock)) :
    (w.graph e).strong arrival waitId := by
  refine ⟨_,_,arrivalHere,waitHere,?_⟩
  change ((w.graph e).po arrival waitId ∨ (w.graph e).po waitId arrival ∨
    ∃ first last : Scope,some Scope.cta=some first ∧ some Scope.cta=some last ∧
      first.includesParticipant (.gpuThread ((geometry p).threadId (coord p 0)))
        (.gpuThread ((geometry p).threadId thread)) ∧
      last.includesParticipant (.gpuThread ((geometry p).threadId thread))
        (.gpuThread ((geometry p).threadId (coord p 0)))) ∧ Proxy.generic=Proxy.generic
  refine ⟨Or.inr (Or.inr ⟨.cta,.cta,rfl,rfl,?_,?_⟩),rfl⟩
  · change ((geometry p).threadId (coord p 0)).cta=((geometry p).threadId thread).cta
    rw [thread_cta,thread_cta]
  · change ((geometry p).threadId thread).cta=((geometry p).threadId (coord p 0)).cta
    rw [thread_cta,thread_cta]

/-- Connect matched real tile phases to the original phase-SW relation.
The phase equalities are inputs from the checked source-rank and complete
source-wait proofs, not extra execution constraints or Pre conditions. -/
theorem source_matching_release_successful_wait_synchronizes
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (arrival waitId arrivalClock waitClock : Nat) (object : PhysicalByte) (arrivalIndex waitIndex : Nat)
    (arrivalHere : (w.graph e).event? arrival=some
      ⟨.program (sourceArrivalAt p (coord p 0) (stageIndex counter) arrivalClock).1,
        .mbarrier (sourceArrivalAt p (coord p 0) (stageIndex counter) arrivalClock).2⟩)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock))
    (arrivalPosition : ExecutionGraph.mbarrierPosition w.mbarriers object arrivalIndex arrival)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers object waitIndex waitId)
    (state : MBarrierCounts) (active : (w.mbarriers.state object arrivalIndex).active=some state)
    (arrivalPhase : state.primary=counter.toNat/2)
    (waitPhase : w.mbarriers.selectedPhase waitId=counter.toNat/2) :
    (w.graph e).mbarrierPhaseSW w.mbarriers arrival waitId := by
  have arrivalRecord : (w.graph e).mbarrier? arrival=
      some (sourceArrivalAt p (coord p 0) (stageIndex counter) arrivalClock).2 := by
    simp [ExecutionGraph.mbarrier?,arrivalHere]
  have waitRecord : (w.graph e).mbarrier? waitId=some (successfulAcquireRecord p thread counter) := by
    simp [ExecutionGraph.mbarrier?,waitHere,successfulAcquireEvent]
  exact graph_matching_arrival_successful_wait_synchronizes p profile initial matrixA matrixB pre e w constraints complete
    object arrivalIndex waitIndex arrival waitId
      (sourceArrivalAt p (coord p 0) (stageIndex counter) arrivalClock).2
      (successfulAcquireRecord p thread counter) ⟨.primary,.parity (phaseWord counter),true,none⟩
      state arrivalPosition waitPosition arrivalRecord waitRecord rfl rfl rfl rfl rfl active
      (arrivalPhase.trans waitPhase.symm)
      (source_release_successful_wait_strong p profile initial e w thread counter arrival waitId
        arrivalClock waitClock arrivalHere waitHere)

#print axioms source_release_successful_wait_strong
#print axioms source_matching_release_successful_wait_synchronizes
end HopperMatmulParam
