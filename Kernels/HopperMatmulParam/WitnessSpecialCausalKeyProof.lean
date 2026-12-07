import Kernels.HopperMatmulParam.WitnessBulkAcquiringClockProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
  (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
  (w : ConsistencyWitness)
local notation "g" => w.graph (matrixObserved p profile initial a b pre)
local notation "matching" => matrixMBarrierMatching p profile initial a b pre
local notation "key" => matrixGraphClockKey p profile initial a b pre w

/-- A comparison of source-derived proof keys, not an issue-to-data
causality axiom for WGMMA. -/
theorem matrix_wgmma_operation_read_key (operation read : Nat)
    (readOf : (g).wgmmaReadOf operation read) :
    (key operation).Before (key read) := by
  obtain ⟨issue,memory,issued,effect,readHere,load,attributes⟩ := readOf
  obtain ⟨point,n,record,issuePoint,issueRecord,operationHere,issueHere,owner,clock,identity,completion⟩ := issued
  have operationEvent := (g).event_of_wgmma_issue operation point n record operationHere
  have phase := matrix_wgmma_issue_phase_zero p profile initial a b pre w operation point n record operationHere
  obtain ⟨event,agent,slot,eventHere,eventOrigin⟩ :=
    matrix_async_effect_origin p profile initial a b pre w issue read issuePoint issueRecord issueHere effect
  rw [matrix_graph_clock_key_program p profile initial a b pre w operation _ point operationEvent rfl,
    matrix_graph_clock_key_async p profile initial a b pre w read event issuePoint.thread issuePoint.instruction agent slot eventHere eventOrigin]
  change (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p point.thread)
    point.instruction point.phase false).Before
    (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p issuePoint.thread) issuePoint.instruction 0 true)
  rw [←owner,←clock,phase]
  exact matrix_source_issue_before_async p profile initial a b pre (matrixOwnerCoord p point.thread) point.instruction

/-- The descriptor's agent remains distinct. Its issuer/instruction matches
the real data issue, so only their proof keys agree. -/
theorem matrix_descriptor_complete_key (issue read complete : Nat)
    (descriptor : (g).tmaDescriptorReadOf issue read)
    (owned : (g).bulkCompleteTxOf issue complete) :
    key read = key complete := by
  obtain ⟨point,dataRecord,address,bytes,descriptorIssue,descriptorPoint,descriptorRecord,memory,
    dataFound,agent,completion,descriptorFound,identities,descriptorCompletion,readEffect,rest⟩ := descriptor
  obtain ⟨actualPoint,actualRecord,actualAddress,actualBytes,control,found,actualCompletion,completeEffect,other⟩ := owned
  have rules := graph_source_async_identity_rules p profile initial a b pre (matrixObserved p profile initial a b pre)
    (matrix_observed_complete p profile initial a b pre) w
  have dataOwner := rules.issueOwner issue point dataRecord dataFound
  have descriptorOwner := rules.issueOwner descriptorIssue descriptorPoint descriptorRecord descriptorFound
  have sameThread : descriptorPoint.thread = point.thread := by
    exact descriptorOwner.1.symm.trans ((congrArg AsyncIdentity.issuer identities).trans dataOwner.1)
  have sameInstruction : descriptorPoint.instruction = point.instruction := by
    exact descriptorOwner.2.symm.trans ((congrArg AsyncIdentity.instruction identities).trans dataOwner.2)
  obtain ⟨readEvent,readAgent,readSlot,readHere,readOrigin⟩ :=
    matrix_async_effect_origin p profile initial a b pre w descriptorIssue read descriptorPoint descriptorRecord descriptorFound readEffect
  obtain ⟨completeEvent,completeAgent,completeSlot,completeHere,completeOrigin⟩ :=
    matrix_async_effect_origin p profile initial a b pre w issue complete point dataRecord dataFound completeEffect
  rw [matrix_graph_clock_key_async p profile initial a b pre w read readEvent descriptorPoint.thread descriptorPoint.instruction readAgent readSlot readHere readOrigin,
    matrix_graph_clock_key_async p profile initial a b pre w complete completeEvent point.thread point.instruction completeAgent completeSlot completeHere completeOrigin,
    sameThread,sameInstruction]

theorem matrix_descriptor_acquiring_clock_key (read waitId : Nat)
    (acquiring : (g).tmaDescriptorAcquiringCompletion matching read waitId) :
    (key read).Before (key waitId) := by
  obtain ⟨issue,record,descriptor,observed,scope,recordHere,acquire⟩ := acquiring
  obtain ⟨complete,owned,before⟩ := matrix_observed_bulk_completion_key p profile initial a b pre w
    issue waitId observed scope record recordHere acquire
  rw [matrix_descriptor_complete_key p profile initial a b pre w issue read complete descriptor owned]
  exact before
end
#print axioms matrix_wgmma_operation_read_key
#print axioms matrix_descriptor_complete_key
#print axioms matrix_descriptor_acquiring_clock_key
end HopperMatmulParam.Witness
