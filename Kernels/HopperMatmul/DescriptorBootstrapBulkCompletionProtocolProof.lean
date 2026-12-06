import Kernels.HopperMatmul.DescriptorBootstrapBulkCompletionSiteProof
import Kernels.HopperMatmul.DescriptorBootstrapMBarrierSerializationProof
import Common.PTX.AsyncEffectIdentityRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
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

/-- Uniqueness is checked on the WHOLE original observed graph: matching
issue identities recover the same source transfer and source inventory
uniqueness then recovers the same event ID. -/
theorem investigation_bulk_completion_unique (w : ConsistencyWitness) (issue first last : Nat)
    (left : (w.graph e).bulkCompleteTxOf issue first)
    (right : (w.graph e).bulkCompleteTxOf issue last) : first=last:=by
  obtain ⟨stageA,roleA,hereA⟩:=investigation_bulk_completion_source profile initial a b pre answers two tail e same
    w issue first left
  obtain ⟨stageB,roleB,hereB⟩:=investigation_bulk_completion_source profile initial a b pre answers two tail e same
    w issue last right
  obtain ⟨point,record,address,bytes,control,issueHere,completion,effectA,rest⟩:=left
  obtain ⟨actualPoint,actualRecord,actualAddress,actualBytes,actualControl,actualHere,actualCompletion,effectB,rest⟩:=right
  have identityA:=(w.graph e).async_effect_identity issue first point record _ issueHere hereA effectA
  have identityB:=(w.graph e).async_effect_identity issue last point record _ issueHere hereB effectB
  have eventEq:=diagnosticCompleteEvent_identity_injective stageA roleA stageB roleB (identityA.trans identityB.symm)
  have sameHere : (w.graph e).event? last=some (diagnosticCompleteEvent stageA roleA):=by
    simpa only [←eventEq] using hereB
  exact investigation_mbarrier_event_id_unique profile initial a b pre answers two tail e same
    w first last (diagnosticCompleteEvent stageA roleA)
    ⟨objectAddress params (coord params 0) stageA,.release,.cluster,
      .update (.completeTx (diagnosticTransferBytes roleA)) none⟩ hereA sameHere rfl

/-- Every actual async complete-tx belongs to its own actual source issue.
No extra event, publication edge or completion history is selected. -/
theorem investigation_bulk_completion_provenance (w : ConsistencyWitness) (id : Nat)
    (event : Event SymbolicByte) (record : MBarrierRecord) (count : Nat)
    (here : (w.graph e).event? id=some event) (asynchronous : event.origin.asyncIdentity?.isSome)
    (kind : event.kind=.mbarrier record) (operation : record.operation=.update (.completeTx count) none) :
    ∃ issue,(w.graph e).bulkCompleteTxOf issue id:=by
  obtain ⟨stage,role,source⟩:=investigation_async_mbarrier_source profile initial a b pre answers two tail e same
    w id event record here asynchronous kind
  obtain ⟨issue,actual,issueHere,completeHere,owned⟩:=
    investigation_owned_prefill_completions profile initial a b pre answers tail e same w stage role
  have actualHere : (w.graph e).event? actual=some event:=by simpa only [←source] using completeHere
  have equal:=investigation_mbarrier_event_id_unique profile initial a b pre answers two tail e same
    w actual id event record actualHere here kind
  rw [equal] at owned
  exact ⟨issue,owned⟩

/-- Complete ORIGINAL BulkCompletionProtocol, on any relation fields of
this same concrete source candidate. Not standalone Consistent. -/
theorem investigation_bulk_completion_protocol (w : ConsistencyWitness) : (w.graph e).BulkCompletionProtocol:=by
  refine ⟨?_,?_,?_⟩
  · exact investigation_bulk_completion_present profile initial a b pre answers two tail e same w
  · exact investigation_bulk_completion_unique profile initial a b pre answers two tail e same w
  · exact investigation_bulk_completion_provenance profile initial a b pre answers two tail e same w

/-- Seven original causality evidence fields, together on ONE witness.
Full WgmmaProtocol and the other original acceptance fields remain open. -/
theorem investigation_seven_protocol_fields :
    (diagnosticGraph e).uniqueProgramPoints ∧
    (diagnosticGraph e).AsyncIdentityRules ∧
    (diagnosticGraph e).SCStructure ∧
    (diagnosticGraph e).FullCTABarrierRules (geometry params) (diagnosticHistoryWitness e).barriers ∧
    (diagnosticGraph e).MBarrierProtocol (diagnosticHistoryWitness e).mbarriers ∧
    ExecutionGraph.mbarrierCausalityCompatible (diagnosticHistoryWitness e).mbarriers
      ((diagnosticGraph e).wgmmaAwareBaseCausality (diagnosticHistoryWitness e).barriers
        (diagnosticHistoryWitness e).mbarriers) ∧
    (diagnosticGraph e).BulkCompletionProtocol:=by
  obtain ⟨points,identities,sc,barriers,mbarriers,serialization⟩:=
    investigation_six_protocol_fields profile initial a b pre answers two tail e same
  exact ⟨points,identities,sc,barriers,mbarriers,serialization,
    investigation_bulk_completion_protocol profile initial a b pre answers two tail e same (diagnosticHistoryWitness e)⟩
end Actual

#print axioms investigation_bulk_completion_unique
#print axioms investigation_bulk_completion_provenance
#print axioms investigation_bulk_completion_protocol
#print axioms investigation_seven_protocol_fields
end HopperMatmul.DescriptorBootstrap
