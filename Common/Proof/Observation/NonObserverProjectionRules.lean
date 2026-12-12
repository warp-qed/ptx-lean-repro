import Common.PTX.Observation.Observation

namespace PTX.Model
universe u
variable {Byte : Type u}

/-- Proof projection for preserving actual events while erasing synthetic
Observer tails. The full execution graph is not changed by this projection. -/
def nonObserverEvent (event : Event Byte) : Option (Event Byte) :=
  match event.origin with
  | .observer _ _=>none
  | _=>some event

theorem non_observer_event_lookup_iff (events : List (Event Byte)) (id : Nat) (event : Event Byte)
    (native : ∀ launch address,event.origin≠.observer launch address) :
    (events[id]?).bind nonObserverEvent=some event ↔ events[id]?=some event := by
  cases found : events[id]? with
  | none=>simp
  | some actual=>
    simp only [Option.bind_some]
    cases origin : actual.origin with
    | program point=>simp only [nonObserverEvent,origin]
    | asynchronous issuer clock agent slot=>simp only [nonObserverEvent,origin]
    | boundary launch=>simp only [nonObserverEvent,origin]
    | observer launch address=>
      simp only [nonObserverEvent,origin,reduceCtorEq,false_iff,Option.some.injEq]
      intro same
      subst actual
      exact native launch address origin

#print axioms non_observer_event_lookup_iff
end PTX.Model
