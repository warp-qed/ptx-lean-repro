import Common.Proof.Execution.Trace.RunEventRules
import Common.PTX.MemoryModel.Consistency
namespace PTX.Model

/-- A real prefix event occurs at one fixed position in the observed graph,
independently of the selected rf/co/sc witness relations. -/
theorem observed_event_of_prefix {launch : KernelLaunch} (e : ObservedExecution launch)
    (admitted : KernelAdmitted launch) (thread : ThreadCoord launch.geometry) (index : Nat)
    (before : index≤e.execution.steps thread) (state : MachineState)
    (reached : MachineState.run launch.program launch.geometry thread launch.profile launch.memory
      (e.execution.oracle thread) index=state)
    (event : Event SymbolicByte) (member : event∈state.events) :
    ∃ id,∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      (e.toGraph rf co sc).event? id=some event := by
  have early : event∈(MachineState.run launch.program launch.geometry thread launch.profile launch.memory
      (e.execution.oracle thread) index).events := by rw [reached];exact member
  have final:=MachineState.run_event_mem_of_le launch.program launch.geometry thread launch.profile launch.memory
    (e.execution.oracle thread) admitted.instructions index (e.execution.steps thread) before event early
  have raw : event∈e.execution.events := (e.execution.event_mem event).mpr ⟨thread,final⟩
  have observed : event∈e.events := by
    simp only [ObservedExecution.events,List.mem_append]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,found⟩:=List.mem_iff_getElem?.mp observed
  exact ⟨id,fun _ _ _=>found⟩

#print axioms observed_event_of_prefix
end PTX.Model
