import Kernels.HopperMatmul.WeakWriteLoopProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem weak_writes_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (property : StateWeakWrites state) :
    StateWeakWrites (RealMemory.writeResult (geometry p) thread state access) := by
  intro event operation actual member eventMemory write
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation actual old eventMemory write
  · have equal:=List.mem_singleton.mp fresh
    subst event
    cases eventMemory
    cases write
    rfl

theorem StoreTrace.weak_writes {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    StateWeakWrites entry → StateWeakWrites final := by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>
    intro property
    exact weak_writes_write_result p thread _ access (ih property)

theorem weak_writes_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateWeakWrites state) :
    StateWeakWrites (exitState p thread state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    simp [exitState,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation access old eventMemory write

/-- Actual completed-source weak-write provenance. Entry parameters are read
directly from the host image; ordinary descriptor and data answers remain arbitrary.
No noMixedSizeRace or Consistent assumption is needed. -/
theorem RawExecutionSnapshot.weak_writes {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    StateWeakWrites snapshot.output.final := by
  have parameterSig:=complete_parameter_weak_writes p profile thread O steps complete 4 (by decide)
  have entrySig:=weak_writes_prefill_entry p thread _ parameterSig
  have prefillSig:=weak_writes_prefill snapshot.entry.prefillData entrySig
  have readySig:=weak_writes_loop_ready p thread _ prefillSig
  have loopSig:=snapshot.loopTrace.weak_writes readySig
  have addressSig:=weak_writes_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopSig
  have writtenSig:=snapshot.output.trace.weak_writes addressSig
  exact weak_writes_exit p thread snapshot.output.written writtenSig

theorem complete_thread_weak_writes (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    StateWeakWrites (runState p profile thread O steps) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.weak_writes complete

#print axioms weak_writes_write_result
#print axioms StoreTrace.weak_writes
#print axioms weak_writes_exit
#print axioms RawExecutionSnapshot.weak_writes
#print axioms complete_thread_weak_writes
end HopperMatmul
