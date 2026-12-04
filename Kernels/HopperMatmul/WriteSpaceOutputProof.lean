import Kernels.HopperMatmul.WriteSpaceLoopProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem write_spaces_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (property : StateWriteSpaces state)
    (allowed : WritableSpace access.footprint.space) :
    StateWriteSpaces (RealMemory.writeResult (geometry p) thread state access) := by
  intro event operation actual member eventMemory write
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation actual old eventMemory write
  · have equal:=List.mem_singleton.mp fresh
    subst event
    cases eventMemory
    cases write
    exact allowed

theorem StoreTrace.write_spaces {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    StateWriteSpaces entry → StateWriteSpaces final := by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>
    intro property
    exact write_spaces_write_result p thread _ access (ih property)
      (made_access_writable_space p thread .global _ _ access (Or.inl rfl) valid)

theorem write_spaces_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateWriteSpaces state) :
    StateWriteSpaces (exitState p thread state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    simp [exitState,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact property event operation access old eventMemory write

/-- Unconditional write-space provenance of every actual completed source
run, retaining arbitrary parameter answers, TMA descriptors, finite polling
and WGMMA result values. This is not a noMixedSizeRace proof. -/
theorem RawExecutionSnapshot.write_spaces {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    StateWriteSpaces snapshot.output.final := by
  have parameterSig:=complete_parameter_write_spaces p profile thread O steps complete 4 (by decide)
  have entrySig:=write_spaces_prefill_entry p thread _ parameterSig
  have prefillSig:=write_spaces_prefill snapshot.entry.prefillData entrySig
  have readySig:=write_spaces_loop_ready p thread _ prefillSig
  have loopSig:=snapshot.loopTrace.write_spaces readySig
  have addressSig:=write_spaces_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopSig
  have writtenSig:=snapshot.output.trace.write_spaces addressSig
  exact write_spaces_exit p thread snapshot.output.written writtenSig

theorem complete_thread_write_spaces (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    StateWriteSpaces (runState p profile thread O steps) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.write_spaces complete

#print axioms write_spaces_write_result
#print axioms StoreTrace.write_spaces
#print axioms write_spaces_exit
#print axioms RawExecutionSnapshot.write_spaces
#print axioms complete_thread_write_spaces
end HopperMatmul
