import Tests.Execution.BulkGroup
import Tests.Execution.CpAsyncMBarrier
import Common.PTX.MemoryModel.Consistency
namespace PTX.Tests.BulkUnifiedAdmission
open PTX.Model
set_option maxHeartbeats 4000000

/-- Reuse the existing real source fixtures and completion contrasts. -/
theorem retained_bulk_program_admitted (completion : AsyncCompletionKind) :
    checkFoundationProgram (BulkGroupExecution.program completion)=.ok () := by
  cases completion <;> rfl

theorem incoming_requires_barrier :
    foundationOpcodeReason 1 (.bulkCopy {BulkGroupExecution.spec with
      route:=.globalToCTA})≠none := by decide

theorem outgoing_rejects_mbarrier :
    foundationOpcodeReason 1 (.bulkCopy {BulkGroupExecution.spec with
      barrier:=some (.sharedCTA,⟨.register 1,0⟩)})≠none := by decide

theorem shared_copy_rejects_gpu_scope :
    foundationOpcodeReason 1 (.bulkCopy {BulkGroupExecution.spec with
      route:=.ctaToCluster,
      semantics:=.relaxed .gpu,barrier:=some (.sharedCluster,⟨.register 1,0⟩)})≠none := by decide

theorem incoming_weak_and_relaxed_admitted :
    foundationOpcodeReason 1 (.bulkCopy {BulkGroupExecution.spec with
      route:=.globalToCTA,
      barrier:=some (.sharedCTA,⟨.register 1,0⟩)})=none ∧
    foundationOpcodeReason 1 (.bulkCopy {BulkGroupExecution.spec with
      route:=.globalToCTA,
      semantics:=.relaxed .gpu,barrier:=some (.sharedCTA,⟨.register 1,0⟩)})=none := by decide

theorem shared_copy_rejects_cache_hint :
    foundationOpcodeReason 1 (.bulkCopy {BulkGroupExecution.spec with
      route:=.ctaToCluster,
      barrier:=some (.sharedCluster,⟨.register 1,0⟩),cachePolicy:=some (.register 2)})≠none := by decide

theorem retained_tracking_forms_admitted (noIncrement : Bool) :
    foundationOpcodeReason 1 (.copyMBarrier (CpAsyncMBarrierExecution.trackingSpec noIncrement))=none := rfl

theorem copy_tracking_rejects_global_barrier :
    foundationOpcodeReason 1 (.copyMBarrier ⟨.global,⟨.register 0,0⟩,false⟩)≠none := by decide

theorem ordinary_and_wgmma_read_wait_rejected :
    foundationOpcodeReason 1 (.asyncWait ⟨.copy,0,.read⟩)≠none ∧
    foundationOpcodeReason 1 (.asyncWait ⟨.wgmma,0,.read⟩)≠none := by decide

#print axioms retained_bulk_program_admitted
#print axioms incoming_requires_barrier
#print axioms outgoing_rejects_mbarrier
#print axioms shared_copy_rejects_gpu_scope
#print axioms retained_tracking_forms_admitted
end PTX.Tests.BulkUnifiedAdmission
