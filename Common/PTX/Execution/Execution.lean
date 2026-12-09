import Common.PTX.Execution.Unified

namespace PTX.Model

/-- K=(P,G,I). The launch environment includes address windows/allocation
layout; initial is total, including arbitrary but fixed uninitialized bytes. -/
structure KernelLaunch where
  program : List Instruction
  geometry : LaunchGeometry
  profile : MachineProfile
  memory : MemoryEnvironment
  initial : InitialMemory

/-- One oracle and one arbitrary finite step count for every launched thread.
There is no cross-thread sequential scheduler. -/
structure ExecutionCandidate (kernel : KernelLaunch) where
  oracle : ThreadCoord kernel.geometry → Oracle
  steps : ThreadCoord kernel.geometry → Nat

namespace ExecutionCandidate
variable {kernel : KernelLaunch}

noncomputable def finalState (e : ExecutionCandidate kernel)
    (thread : ThreadCoord kernel.geometry) : MachineState :=
  MachineState.run kernel.program kernel.geometry thread kernel.profile
    kernel.memory (e.oracle thread) (e.steps thread)

noncomputable def threadEvents (e : ExecutionCandidate kernel)
    (thread : ThreadCoord kernel.geometry) : List (Event SymbolicByte) :=
  (e.finalState thread).events

/-- Enumeration assigns finite event IDs only. List order between different
threads is not program order, coherence order or an execution schedule. -/
noncomputable def events (e : ExecutionCandidate kernel) : List (Event SymbolicByte) :=
  kernel.geometry.threadCoords.flatMap e.threadEvents

def Complete (e : ExecutionCandidate kernel) : Prop :=
  ∀ thread, (e.finalState thread).status = .exited

def FaultFree (e : ExecutionCandidate kernel) : Prop :=
  ∀ thread reason, (e.finalState thread).status ≠ .fault reason

theorem complete_faultFree (e : ExecutionCandidate kernel) (h : e.Complete) :
    e.FaultFree := by
  intro thread reason
  rw [h thread]
  exact MachineStatus.noConfusion

theorem event_mem (e : ExecutionCandidate kernel) (event : Event SymbolicByte) :
    event ∈ e.events ↔ ∃ thread, event ∈ e.threadEvents thread := by
  simp only [events, List.mem_flatMap]
  constructor
  · rintro ⟨thread, _, hevent⟩
    exact ⟨thread, hevent⟩
  · rintro ⟨thread, hevent⟩
    exact ⟨thread, kernel.geometry.threadCoord_mem thread, hevent⟩

/-- Relations are candidate witnesses, not an assertion of consistency. Logical
observer events/boundary events are added by the observation construction. -/
noncomputable def toGraph (e : ExecutionCandidate kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (sc : Rel Nat) : ExecutionGraph SymbolicByte :=
  { events := e.events
    layout := kernel.memory.layout
    initial := kernel.initial
    rf := rf
    co := co
    sc := sc }

end ExecutionCandidate
end PTX.Model
