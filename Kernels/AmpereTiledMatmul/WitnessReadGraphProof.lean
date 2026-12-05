import Kernels.AmpereTiledMatmul.WitnessReadFinalProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem execution_active_reads (p : Params) (profile : MachineProfile) (c : ActiveInput p) :
    ReadEvents (PositiveReadAt p c)
      ((observed p profile c.initial c.a c.b c.pre).execution.threadEvents c.thread) := by
  have contextEq : (⟨c.initial,c.a,c.b,c.pre,c.thread,c.active⟩ : ActiveInput p)=c:=by cases c;rfl
  have actual:=actual_final_positive_reads p profile c defaultTail
  simpa only [observed,execution,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,kernel,
    c.active,↓reduceDIte,↓reduceIte,Bool.false_eq_true,contextEq,runState] using actual

theorem inactive_final_input_reads (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (inactive : tileInactive p thread p.m p.n=true) :
    ReadEvents (fun _ access=>InputByteRead p initial access)
      (runState p profile thread defaultTail 21).events := by
  rw [actual_inactive_exit p profile thread defaultTail inactive]
  apply exit_read_events
  rw [(dispatch_frame p thread p.m p.n (start p thread)).2.2.1]
  exact parameter_prefix_input_reads p initial a b pre thread 6 (by decide)

theorem execution_inactive_reads (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (inactive : tileInactive p thread p.m p.n=true) :
    ReadEvents (fun _ access=>InputByteRead p initial access)
      ((observed p profile initial a b pre).execution.threadEvents thread) := by
  have actual:=inactive_final_input_reads p profile initial a b pre thread inactive
  simpa only [observed,execution,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,kernel,
    inactive,↓reduceDIte,↓reduceIte,Bool.true_eq_false,runState] using actual

/-- Every native actual read is initialized input or one exact positive
matrix-data access. Inactive threads are covered rather than omitted. -/
theorem execution_thread_read_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈(observed p profile initial a b pre).execution.threadEvents thread)
    (memory : event.memory?=some operation) (reading : operation.read=some access) :
    InputByteRead p initial access ∨
      ∃ active : tileInactive p thread p.m p.n=false,
        PositiveReadAt p ⟨initial,a,b,pre,thread,active⟩ event access := by
  by_cases active : tileInactive p thread p.m p.n=false
  · exact Or.inr ⟨active,execution_active_reads p profile ⟨initial,a,b,pre,thread,active⟩
      event operation access member memory reading⟩
  · have inactive : tileInactive p thread p.m p.n=true:=by
      cases value : tileInactive p thread p.m p.n <;> simp_all
    exact Or.inl (execution_inactive_reads p profile initial a b pre thread inactive
      event operation access member memory reading)

#print axioms execution_thread_read_cases
end AmpereTiledMatmul.Witness
