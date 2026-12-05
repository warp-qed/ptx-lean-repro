import Common.PTX.CausalityProtocolEvidence
import Kernels.HopperMatmul.DescriptorBootstrapCtaTraceProof
import Common.PTX.WgmmaReadSourceRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The first real group wait precedes EVERY actual stage1 source wait via
the real full-CTA barrier of source ordinal1. No dense matching labels,
inter-thread event-list order or expected data value is assumed. -/
theorem FirstReadCompletion.group_wait_before_stage1
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (read : FirstReadCompletion e w loop)
    (constraints : CausalityProtocolEvidence e w) (thread : ThreadCoord (geometry params)) (wait : Nat)
    (waitHere : (w.graph e).event? wait=some (successfulAcquireEvent params thread 1 (prefillSteps params thread+40))) :
    (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers read.wait wait:=by
  let first:=coord params 8
  let pointA:=sourceCtaPoint params first 34
  let pointB:=sourceCtaPoint params thread (prefillSteps params thread+25)
  have sourcesA:=investigation_thread_cta_points profile initial a b pre answers two tail e same first false
  have sourcesB:=investigation_thread_cta_points profile initial a b pre answers two tail e same thread false
  have hereA : (sourceCtaPoints false (e.execution.finalState first).events)[1]?=some pointA:=by rw [sourcesA];rfl
  have hereB : (sourceCtaPoints false (e.execution.finalState thread).events)[1]?=some pointB:=by rw [sourcesB];rfl
  obtain ⟨arrival,ret,actual,arrivalHere,returnHere,normalized,barrier⟩:=graph_cta_same_source_ordinal_synchronizes
    params profile initial e w constraints loop.complete source_admitted first thread 1
    pointA.1 pointB.1 pointA.2 pointB.2 hereA hereB
  have groupPoint:=(w.graph e).async_wait_program_point read.wait _ _ read.waitHere
  have arrivalPoint:=cta_arrival_program_point (w.graph e) arrival pointA.1 pointA.2 arrivalHere
  have beforeArrival : (w.graph e).po read.wait arrival:=
    (w.graph e).po_of_instruction_lt read.wait arrival _ _ groupPoint arrivalPoint rfl (by decide)
  obtain ⟨event,retHere,retOrigin,retKind⟩:=(w.graph e).return_info ret actual pointB.2 returnHere
  have retPoint:=(w.graph e).program_point_of_event ret event actual retHere retOrigin
  have waitPoint:=(w.graph e).program_point_of_event wait _
    ⟨(geometry params).threadId thread,prefillSteps params thread+40,0,0⟩ waitHere rfl
  have actualThread:=congrArg ProgramPoint.thread normalized
  have actualClock:=congrArg ProgramPoint.instruction normalized
  have afterReturn : (w.graph e).po ret wait:=by
    apply (w.graph e).po_of_instruction_lt ret wait _ _ retPoint waitPoint
    · exact actualThread
    · change actual.instruction<prefillSteps params thread+40
      change actual.instruction=prefillSteps params thread+25 at actualClock
      omega
  apply Rel.tc_trans ((w.graph e).po_into_wgmma_base w.barriers w.mbarriers beforeArrival)
  apply Rel.tc_trans
    ((w.graph e).copy_aware_base_subset_wgmma_base w.barriers w.mbarriers
      ((w.graph e).ordinary_base_subset_copy_aware_base w.barriers w.mbarriers
        ((w.graph e).sw_into_ordinary_base w.barriers (Or.inr (Or.inl barrier)))))
  exact (w.graph e).po_into_wgmma_base w.barriers w.mbarriers afterReturn

/-- Both the actual input read and any WGMMA operation owning that input
reach the later wait. This covers both alternatives of bulkToWgmmaCause. -/
theorem FirstReadCompletion.before_stage1
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (read : FirstReadCompletion e w loop)
    (constraints : CausalityProtocolEvidence e w) (thread : ThreadCoord (geometry params)) (wait : Nat)
    (waitHere : (w.graph e).event? wait=some (successfulAcquireEvent params thread 1 (prefillSteps params thread+40))) :
    (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers read.id wait ∧
      ∀ operation,(w.graph e).wgmmaReadOf operation read.id →
        (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers operation wait:=by
  have groupToWait:=read.group_wait_before_stage1 profile initial a b pre answers two tail e same w loop
    constraints thread wait waitHere
  constructor
  · apply Rel.tc_trans
      ((w.graph e).copy_aware_base_subset_wgmma_base w.barriers w.mbarriers
        (Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr read.completed))))))))
    exact groupToWait
  · intro operation owns
    obtain ⟨point,pointHere,issuer,clock⟩:=(w.graph e).wgmma_read_program_source operation read.id _
      ((geometry params).threadId (coord params 8)) 31 0 8 read.here rfl owns
    have groupPoint:=(w.graph e).async_wait_program_point read.wait _ _ read.waitHere
    have before : (w.graph e).po operation read.wait:=by
      apply (w.graph e).po_of_instruction_lt operation read.wait _ _ pointHere groupPoint issuer
      change point.instruction<33
      rw [clock]
      decide
    exact Rel.tc_trans ((w.graph e).po_into_wgmma_base w.barriers w.mbarriers before) groupToWait

#print axioms FirstReadCompletion.group_wait_before_stage1
#print axioms FirstReadCompletion.before_stage1
end HopperMatmul.DescriptorBootstrap
