import Kernels.HopperMatmul.DescriptorBootstrapMBarrierSiteProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticBarrierRecord (stage : Fin 2) (index : Nat) : MBarrierRecord:=
  ⟨objectAddress params (coord params 0) stage,
    if index=0 then .relaxed else if index<4 then .release else .acquire,
    if index=2 ∨ index=3 then .cluster else .cta,
    diagnosticBarrierOperation index⟩

theorem diagnosticBarrierRecord_qualifiers (stage : Fin 2) (index : Nat) :
    (diagnosticBarrierRecord stage index).qualifiersValid:=by
  unfold diagnosticBarrierRecord diagnosticBarrierOperation MBarrierRecord.qualifiersValid
  split_ifs <;> simp_all <;> omega

/-- The proposed state-transition record is exactly the real source site's
full record, after equality of CTA addresses and the two actual parity words
is proved. It is not an assumed replacement for the emitted event. -/
theorem diagnosticBarrierSiteEvent_kind (stage : Fin 2) (site : Fin 132) :
    (diagnosticBarrierSiteEvent stage site).kind=.mbarrier (diagnosticBarrierRecord stage site.val):=by
  by_cases zero : site.val=0
  · simp [diagnosticBarrierSiteEvent,zero,initializationEvent,diagnosticBarrierRecord,diagnosticBarrierOperation]
  by_cases one : site.val=1
  · simp [diagnosticBarrierSiteEvent,zero,one,diagnosticThreadArrivalEvent,diagnosticBarrierRecord,diagnosticBarrierOperation]
  by_cases two : site.val=2
  · simp [diagnosticBarrierSiteEvent,zero,one,two,diagnosticCompleteEvent,
      diagnosticBarrierRecord,diagnosticBarrierOperation,diagnosticTransferBytes]
  by_cases three : site.val=3
  · simp [diagnosticBarrierSiteEvent,zero,one,two,three,diagnosticCompleteEvent,
      diagnosticBarrierRecord,diagnosticBarrierOperation,diagnosticTransferBytes]
  have later : ¬site.val<4:=by omega
  simp only [diagnosticBarrierSiteEvent,zero,one,two,three,reduceIte]
  fin_cases stage <;>
    simp [successfulAcquireEvent,successfulAcquireRecord,diagnosticBarrierRecord,diagnosticBarrierOperation,
      zero,one,two,three,later,objectAddress,thread_cta,stageIndex,phaseWord] <;> rfl

theorem diagnosticBarrierRecord_layout (stage : Fin 2) (index : Nat) :
    (memory params).layout (diagnosticBarrierRecord stage index).address=some (stageObject stage):=
  barrier_object_layout params (coord params 0) stage

private theorem diagnosticBarrierOperation_low_injective (first last : Nat) (small : first<4)
    (equal : diagnosticBarrierOperation first=diagnosticBarrierOperation last) : first=last:=by
  have cases : first=0 ∨ first=1 ∨ first=2 ∨ first=3:=by omega
  rcases cases with rfl | rfl | rfl | rfl
  all_goals
    simp only [diagnosticBarrierOperation] at equal
    split_ifs at equal <;> simp_all

theorem diagnosticBarrierOperation_equal (first last : Nat)
    (equal : diagnosticBarrierOperation first=diagnosticBarrierOperation last) :
    first=last ∨ (4≤first ∧ 4≤last):=by
  by_cases smallFirst : first<4
  · exact Or.inl (diagnosticBarrierOperation_low_injective first last smallFirst equal)
  by_cases smallLast : last<4
  · exact Or.inl (diagnosticBarrierOperation_low_injective last first smallLast equal.symm).symm
  · exact Or.inr ⟨by omega,by omega⟩

#print axioms diagnosticBarrierRecord_qualifiers
#print axioms diagnosticBarrierSiteEvent_kind
#print axioms diagnosticBarrierRecord_layout
#print axioms diagnosticBarrierOperation_equal
end HopperMatmul.DescriptorBootstrap
