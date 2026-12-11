import Tests.Execution.TensorMapHistory.ControlInventoryProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- A proof-side lookup normal form, retaining the original full event list. -/
def projectionAt {α : Type} (projection : Event SymbolicByte → Option α)
    (events : List (Event SymbolicByte)) (index : Nat) : Option α :=
  events[index]?.bind projection

theorem projection_at_append {α : Type} (projection : Event SymbolicByte → Option α)
    (left right : List (Event SymbolicByte)) (index : Nat) :
    projectionAt projection (left++right) index=
      if index<left.length then projectionAt projection left index
      else projectionAt projection right (index-left.length) := by
  by_cases before : index<left.length <;>
    simp [projectionAt,List.getElem?_append,before]

theorem observer_projection_absent {α : Type} (projection : Event SymbolicByte → Option α)
    (absent : ∀ launch site value,projection (observerEvent launch site value)=none)
    {kernel : KernelLaunch} (e : ObservedExecution kernel) (index : Nat) :
    projectionAt projection e.observerEvents index=none := by
  unfold projectionAt ObservedExecution.observerEvents
  rw [List.getElem?_map]
  cases here : e.domain.sites[index]? with
  | none=>rfl
  | some site=>exact absent kernel.geometry.launch site (e.observed site.physical)

theorem actual_history_projection {α : Type} (projection : Event SymbolicByte → Option α)
    (absent : ∀ launch site value,projection (observerEvent launch site value)=none)
    (w : ConsistencyWitness) (profile : MachineProfile) (first second : BitVec 64) (index : Nat) :
    projectionAt projection (w.graph (.stream (history profile first second) memoryPlan)).events index=
      if index<9 then projectionAt projection producerCore index
      else if index-9<160 then none
      else if index-9-160<21 then projectionAt projection (consumerCore first second) (index-9-160)
      else none := by
  rw [actual_history_events]
  simp only [projection_at_append,producer_core_length,consumer_core_length,
    producer_observers_length,observer_projection_absent projection absent]
end PTX.Model.Tests.TensorMapHistory
