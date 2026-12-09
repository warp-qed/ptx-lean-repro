import Common.Proof.Execution.Collectives.MBarrierProjectionRules
import Mathlib.Data.List.Nodup
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem mem_mbarrierEvents (events : List (Event SymbolicByte)) (event : Event SymbolicByte) :
    event∈mbarrierEvents events ↔ event∈events ∧ ∃ record,event.kind=.mbarrier record:=by
  constructor
  · intro member
    obtain ⟨actual,here,projected⟩:=List.mem_filterMap.mp member
    cases kind : actual.kind <;> simp [Event.mbarrierOnly?,kind] at projected
    all_goals subst event;exact ⟨here,_,kind⟩
  · rintro ⟨member,record,kind⟩
    exact List.mem_filterMap.mpr ⟨event,member,by simp [Event.mbarrierOnly?,kind]⟩

namespace ExecutionGraph
/-- Uniqueness of actual mbarrier records follows from their source-list
projection. Non-barrier memory records remain outside this argument. -/
theorem mbarrier_event_unique_of_projection_nodup (g : ExecutionGraph SymbolicByte)
    (unique : (mbarrierEvents g.events).Nodup)
    (first last : Nat) (event : Event SymbolicByte) (record : MBarrierRecord)
    (left : g.event? first=some event) (right : g.event? last=some event)
    (kind : event.kind=.mbarrier record) : first=last:=by
  have pairs:=List.pairwise_filterMap.mp
    (show List.Pairwise (fun first last : Event SymbolicByte=>first≠last) (g.events.filterMap Event.mbarrierOnly?) from unique)
  obtain ⟨firstBound,firstEq⟩:=List.getElem?_eq_some_iff.mp left
  obtain ⟨lastBound,lastEq⟩:=List.getElem?_eq_some_iff.mp right
  have projected : event.mbarrierOnly?=some event:=by simp [Event.mbarrierOnly?,kind]
  by_contra different
  rcases Nat.lt_or_gt_of_ne different with before | after
  · have bad:=pairs.rel_getElem_of_lt firstBound lastBound before
    rw [firstEq,lastEq] at bad
    exact bad event projected event projected rfl
  · have bad:=pairs.rel_getElem_of_lt lastBound firstBound after
    rw [lastEq,firstEq] at bad
    exact bad event projected event projected rfl
end ExecutionGraph
#print axioms mem_mbarrierEvents
#print axioms ExecutionGraph.mbarrier_event_unique_of_projection_nodup
end PTX.Model
