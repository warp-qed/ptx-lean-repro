import Kernels.HopperMatmul.DescriptorBootstrapMBarrierGraphProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem coord_from_local_lane (p : Params) (thread : ThreadCoord (geometry p)) :
    coord p thread.localThread.x=thread:=by
  apply (geometry p).threadId_injective
  apply warpgroup_lane_identifies_thread _ _ (all_same_warpgroup p _ _)
  rw [warpgroup_lane,warpgroup_lane]
  rfl

theorem producer_coord_zero (p : Params) (thread : ThreadCoord (geometry p))
    (producer : producerFlag p thread=true) : thread=coord p 0:=by
  have zero:=(producer_iff_thread_zero p thread).mp producer
  have lane : thread.localThread.x=(0 : Fin 128):=by apply Fin.ext;exact zero
  rw [←coord_from_local_lane p thread,lane]

/-- Concrete source sites for ONE opaque object: four producer records and
one wait from each launched lane. This supplies no assumed protocol. -/
def diagnosticBarrierSiteEvent (stage : Fin 2) (site : Fin 132) : Event SymbolicByte:=
  if site.val=0 then initializationEvent params (coord params 0) stage (8+stage.val)
  else if site.val=1 then diagnosticThreadArrivalEvent (coord params 0) stage
  else if site.val=2 then diagnosticCompleteEvent stage 0
  else if site.val=3 then diagnosticCompleteEvent stage 1
  else
    let lane : Fin 128:=⟨site.val-4,by have h:=site.isLt;omega⟩
    successfulAcquireEvent params (coord params lane) (BitVec.ofNat 32 stage.val)
      (waitClock (coord params lane) stage)

theorem producer_prefix_in_inventory (event : Event SymbolicByte)
    (member : event∈diagnosticMBarrierPrefix (coord params 0)) :
    event∈(geometry params).threadCoords.flatMap diagnosticThreadMBarrierEvents:=by
  apply List.mem_flatMap.mpr
  refine ⟨coord params 0,(geometry params).threadCoord_mem _,?_⟩
  have producer : producerFlag params (coord params 0)=true:=by decide
  change event∈(if producerFlag params (coord params 0) then diagnosticMBarrierPrefix (coord params 0) else [])++_
  rw [producer]
  exact List.mem_append_left _ member

theorem diagnosticBarrierSiteEvent_in_inventory (stage : Fin 2) (site : Fin 132) :
    diagnosticBarrierSiteEvent stage site∈(geometry params).threadCoords.flatMap diagnosticThreadMBarrierEvents:=by
  by_cases zero : site.val=0
  · apply producer_prefix_in_inventory
    fin_cases stage <;> simp [diagnosticBarrierSiteEvent,zero,diagnosticMBarrierPrefix]
  by_cases one : site.val=1
  · apply producer_prefix_in_inventory
    fin_cases stage <;> simp [diagnosticBarrierSiteEvent,zero,one,diagnosticMBarrierPrefix]
  by_cases two : site.val=2
  · apply producer_prefix_in_inventory
    fin_cases stage <;> simp [diagnosticBarrierSiteEvent,zero,one,two,diagnosticMBarrierPrefix,
      diagnosticCompleteEvent,diagnosticThreadCompleteEvent]
  by_cases three : site.val=3
  · apply producer_prefix_in_inventory
    fin_cases stage <;> simp [diagnosticBarrierSiteEvent,zero,one,two,three,diagnosticMBarrierPrefix,
      diagnosticCompleteEvent,diagnosticThreadCompleteEvent]
  let lane : Fin 128:=⟨site.val-4,by have h:=site.isLt;omega⟩
  apply List.mem_flatMap.mpr
  refine ⟨coord params lane,(geometry params).threadCoord_mem _,?_⟩
  change _∈(if producerFlag params (coord params lane) then diagnosticMBarrierPrefix (coord params lane) else [])++_
  apply List.mem_append_right
  fin_cases stage <;> simp [diagnosticBarrierSiteEvent,zero,one,two,three,lane]

theorem diagnostic_wait_is_site (thread : ThreadCoord (geometry params)) (stage : Fin 2) :
    successfulAcquireEvent params thread (BitVec.ofNat 32 stage.val) (waitClock thread stage)=
      diagnosticBarrierSiteEvent stage ⟨4+thread.localThread.x.val,by have h : thread.localThread.x.val<128:=thread.localThread.x.isLt;omega⟩:=by
  have n0 : 4+thread.localThread.x.val≠0:=by omega
  have n1 : 4+thread.localThread.x.val≠1:=by omega
  have n2 : 4+thread.localThread.x.val≠2:=by omega
  have n3 : 4+thread.localThread.x.val≠3:=by omega
  simp only [diagnosticBarrierSiteEvent,n0,n1,n2,n3,reduceIte]
  have lane : (⟨4+thread.localThread.x.val-4,by have h : thread.localThread.x.val<128:=thread.localThread.x.isLt;omega⟩:Fin 128)=thread.localThread.x:=by
    apply Fin.ext
    change 4+thread.localThread.x.val-4=thread.localThread.x.val
    omega
  rw [lane,coord_from_local_lane]

/-- Every graph-relevant record has a real site. No completion or wait is
discarded to make the proposed history fit its state transitions. -/
theorem diagnosticMBarrierInventory_has_site (event : Event SymbolicByte)
    (member : event∈(geometry params).threadCoords.flatMap diagnosticThreadMBarrierEvents) :
    ∃ stage : Fin 2,∃ site : Fin 132,event=diagnosticBarrierSiteEvent stage site:=by
  obtain ⟨thread,launched,member⟩:=List.mem_flatMap.mp member
  change event∈(if producerFlag params thread then diagnosticMBarrierPrefix thread else [])++_ at member
  rcases List.mem_append.mp member with prefixMember | wait
  · cases flag : producerFlag params thread
    · simp [flag] at prefixMember
    · simp only [flag,reduceIte] at prefixMember
      have zero:=producer_coord_zero params thread flag
      rw [zero] at prefixMember
      simp only [diagnosticMBarrierPrefix,List.mem_cons,List.not_mem_nil,or_false] at prefixMember
      rcases prefixMember with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0,0,rfl⟩
      · exact ⟨1,0,rfl⟩
      · exact ⟨0,1,rfl⟩
      · exact ⟨0,2,rfl⟩
      · exact ⟨0,3,rfl⟩
      · exact ⟨1,1,rfl⟩
      · exact ⟨1,2,rfl⟩
      · exact ⟨1,3,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at wait
    rcases wait with rfl | rfl
    · exact ⟨0,_,diagnostic_wait_is_site thread 0⟩
    · exact ⟨1,_,diagnostic_wait_is_site thread 1⟩

#print axioms coord_from_local_lane
#print axioms producer_coord_zero
#print axioms diagnosticBarrierSiteEvent_in_inventory
#print axioms diagnostic_wait_is_site
#print axioms diagnosticMBarrierInventory_has_site
end HopperMatmul.DescriptorBootstrap
