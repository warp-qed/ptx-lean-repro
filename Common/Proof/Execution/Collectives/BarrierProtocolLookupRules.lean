import Common.PTX.MemoryModel.Protocols.Barrier

namespace PTX.Model
universe u
variable {Byte : Type u}

/-- Proof-side projection retaining only actual program thread exits. -/
def threadExitPoint (event : Event Byte) : Option ProgramPoint :=
  match event.origin,event.kind with
  | .program point,.threadExit=>some point
  | _,_=>none

theorem thread_exit_point_lookup_iff (events : List (Event Byte)) (id : Nat) (point : ProgramPoint) :
    (events[id]?).bind threadExitPoint=some point ↔
      ∃ event,events[id]?=some event ∧ event.origin=.program point ∧ event.kind=.threadExit := by
  cases found : events[id]? with
  | none=>simp
  | some event=>
    simp only [Option.bind_some,Option.some.injEq,exists_eq_left]
    cases origin : event.origin <;> cases kind : event.kind <;> simp_all [threadExitPoint]

namespace ExecutionGraph

/-- Transfer every original full-CTA rule under actual record/order and
thread-exit equality. Exit exemptions and named participant counts remain. -/
theorem full_cta_barrier_rules_of_lookup_eq (oldGraph newGraph : ExecutionGraph Byte)
    (geometry : LaunchGeometry) (matching : BarrierMatching)
    (arrivals : newGraph.barrierArrival?=oldGraph.barrierArrival?)
    (returns : newGraph.barrierReturn?=oldGraph.barrierReturn?)
    (order : newGraph.po=oldGraph.po)
    (exits : ∀ thread,
      (∃ id event point,newGraph.event? id=some event ∧ event.origin=.program point ∧
        point.thread=thread ∧ event.kind=.threadExit) ↔
      (∃ id event point,oldGraph.event? id=some event ∧ event.origin=.program point ∧
        point.thread=thread ∧ event.kind=.threadExit))
    (rules : oldGraph.FullCTABarrierRules geometry matching) :
    newGraph.FullCTABarrierRules geometry matching where
  resourceBounds := by simpa only [arrivals] using rules.resourceBounds
  ownArrival := by simpa only [arrivalOf,arrivals,returns,order] using rules.ownArrival
  uniqueArrival := by simpa only [arrivals] using rules.uniqueArrival
  generationOrder := by simpa only [arrivals,order] using rules.generationOrder
  ready := by simpa only [arrivalOf,exitedBeforeGeneration,arrivals,returns,exits] using rules.ready
  namedCountReady := by simpa only [arrivalOf,exitedBeforeGeneration,arrivals,returns,exits] using rules.namedCountReady
  pairedReturn := by simpa only [PairedBarrierReturns,arrivals,returns] using rules.pairedReturn

end ExecutionGraph
#print axioms thread_exit_point_lookup_iff
#print axioms ExecutionGraph.full_cta_barrier_rules_of_lookup_eq
end PTX.Model
