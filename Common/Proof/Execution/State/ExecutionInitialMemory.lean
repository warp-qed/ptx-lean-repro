import Common.PTX.Observation.Observation

namespace PTX.Model

def KernelLaunch.withInitial (kernel : KernelLaunch) (initial : InitialMemory) : KernelLaunch :=
  {kernel with initial:=initial}

namespace ExecutionCandidate
variable {kernel : KernelLaunch}

/-- The operational thread interpreter uses the captured launch environment.
Rebase only the byte-graph initial map; host argument image and address
metadata remain the original G. Memory-consistency claims still depend on I. -/
def rebaseInitial (e : ExecutionCandidate kernel) (initial : InitialMemory) :
    ExecutionCandidate (kernel.withInitial initial) :=
  ⟨e.oracle,e.steps⟩

theorem rebaseInitial_finalState (e : ExecutionCandidate kernel) (initial : InitialMemory)
    (thread : ThreadCoord kernel.geometry) :
    (e.rebaseInitial initial).finalState thread=e.finalState thread := rfl

theorem rebaseInitial_events (e : ExecutionCandidate kernel) (initial : InitialMemory) :
    (e.rebaseInitial initial).events=e.events := rfl

theorem rebaseInitial_complete_iff (e : ExecutionCandidate kernel) (initial : InitialMemory) :
    (e.rebaseInitial initial).Complete ↔ e.Complete := Iff.rfl
end ExecutionCandidate

namespace ObservedExecution
variable {kernel : KernelLaunch}

/-- Transport actual traces/observation sites while keeping all relation
witnesses external. Consistency and unallocated-byte observations may change
when their initial map changes. -/
def rebaseInitial (e : ObservedExecution kernel) (initial : InitialMemory) :
    ObservedExecution (kernel.withInitial initial) :=
  ⟨e.execution.rebaseInitial initial,e.domain,e.observed⟩

theorem rebaseInitial_events (e : ObservedExecution kernel) (initial : InitialMemory) :
    (e.rebaseInitial initial).events=e.events := rfl

theorem rebaseInitial_memory (e : ObservedExecution kernel) (initial : InitialMemory)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (sc : Rel Nat) (id : Nat) :
    ((e.rebaseInitial initial).toGraph rf co sc).memory? id=
      (e.toGraph rf co sc).memory? id := rfl

#print axioms rebaseInitial_events
#print axioms rebaseInitial_memory
end ObservedExecution

#print axioms ExecutionCandidate.rebaseInitial_finalState
#print axioms ExecutionCandidate.rebaseInitial_events
#print axioms ExecutionCandidate.rebaseInitial_complete_iff
end PTX.Model
