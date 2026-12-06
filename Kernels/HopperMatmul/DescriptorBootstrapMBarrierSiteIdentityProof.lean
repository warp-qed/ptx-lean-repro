import Kernels.HopperMatmul.DescriptorBootstrapMBarrierRecordProof
import Common.PTX.EventIndexRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem diagnosticBarrierSiteEvent_site_injective (stage : Fin 2) :
    Function.Injective (diagnosticBarrierSiteEvent stage):=by
  intro first last equal
  have records : diagnosticBarrierRecord stage first.val=diagnosticBarrierRecord stage last.val:=
    EventKind.mbarrier.inj ((diagnosticBarrierSiteEvent_kind stage first).symm.trans
      ((congrArg Event.kind equal).trans (diagnosticBarrierSiteEvent_kind stage last)))
  have operations:=congrArg MBarrierRecord.operation records
  change diagnosticBarrierOperation first.val=diagnosticBarrierOperation last.val at operations
  rcases diagnosticBarrierOperation_equal first.val last.val operations with same | ⟨firstLater,lastLater⟩
  · exact Fin.ext same
  · have origin:=congrArg Event.origin equal
    simp only [diagnosticBarrierSiteEvent,
      show first.val≠0 from by omega,show first.val≠1 from by omega,
      show first.val≠2 from by omega,show first.val≠3 from by omega,
      show last.val≠0 from by omega,show last.val≠1 from by omega,
      show last.val≠2 from by omega,show last.val≠3 from by omega,reduceIte,
      successfulAcquireEvent] at origin
    have points:=EventOrigin.program.inj origin
    have threads:=congrArg ProgramPoint.thread points
    have coordinates:=(geometry params).threadId_injective threads
    have lanes:=congrArg (fun coord : ThreadCoord (geometry params)=>coord.localThread.x.val) coordinates
    change first.val-4=last.val-4 at lanes
    apply Fin.ext
    omega

theorem diagnosticBarrierSiteEvent_stage_injective
    (first last : Fin 2) (site actual : Fin 132)
    (equal : diagnosticBarrierSiteEvent first site=diagnosticBarrierSiteEvent last actual) : first=last:=by
  have records : diagnosticBarrierRecord first site.val=diagnosticBarrierRecord last actual.val:=
    EventKind.mbarrier.inj ((diagnosticBarrierSiteEvent_kind first site).symm.trans
      ((congrArg Event.kind equal).trans (diagnosticBarrierSiteEvent_kind last actual)))
  have addresses:=congrArg MBarrierRecord.address records
  have physical:=congrArg (memory params).layout addresses
  rw [diagnosticBarrierRecord_layout,diagnosticBarrierRecord_layout] at physical
  exact stage_object_injective (Option.some.inj physical)

/-- Both stage and within-object site are recovered from the real event. -/
theorem diagnosticBarrierSiteEvent_injective :
    Function.Injective (fun pair : Fin 2×Fin 132=>diagnosticBarrierSiteEvent pair.1 pair.2):=by
  rintro ⟨first,site⟩ ⟨last,actual⟩ equal
  have stages:=diagnosticBarrierSiteEvent_stage_injective first last site actual equal
  subst last
  exact Prod.ext rfl (diagnosticBarrierSiteEvent_site_injective first equal)

#print axioms diagnosticBarrierSiteEvent_site_injective
#print axioms diagnosticBarrierSiteEvent_stage_injective
#print axioms diagnosticBarrierSiteEvent_injective
end HopperMatmul.DescriptorBootstrap
