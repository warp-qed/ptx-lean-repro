import Kernels.HopperMatmul.SourceProgramIdentityLoopProof
import Common.PTX.ProgramIdentityGraphRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem program_identity_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte)
    (property : StateProgramIdentity ((geometry p).threadId thread) state) :
    StateProgramIdentity ((geometry p).threadId thread) (RealMemory.writeResult (geometry p) thread state access):=by
  exact MachineState.emit_one_program_identity state (geometry p) thread
    (.memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩)
    property (by intro use bad;cases bad)

theorem StoreTrace.program_identity {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    StateProgramIdentity ((geometry p).threadId thread) entry →
      StateProgramIdentity ((geometry p).threadId thread) final:=by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>
    intro property
    exact program_identity_write_result p thread _ access (ih property)

theorem program_identity_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateProgramIdentity ((geometry p).threadId thread) state) :
    StateProgramIdentity ((geometry p).threadId thread) (exitState p thread state):=by
  have emitted:=MachineState.emit_one_program_identity state (geometry p) thread .threadExit property (by intro use bad;cases bad)
  exact state_program_identity_of_events_equal _ ((state.emitKinds (geometry p) thread [.threadExit]).advance) _
    rfl (Nat.le_refl _) emitted

/-- Covers every actual completed source execution, including arbitrary ordinary
Oracle answers, arbitrary successful polling histories, and active refills.
This is identity/provenance evidence only; it asserts no memory-order edges. -/
theorem RawExecutionSnapshot.program_identity {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    StateProgramIdentity ((geometry p).threadId thread) snapshot.output.final:=by
  have parameterIdentity:=complete_parameter_program_identity p profile thread O steps complete 4 (by decide)
  have entryIdentity:=program_identity_prefill_entry p thread _ parameterIdentity
  have prefillIdentity:=program_identity_prefill snapshot.entry.prefillData entryIdentity
  have readyIdentity:=program_identity_loop_ready p thread _ prefillIdentity
  have loopIdentity:=snapshot.loopTrace.program_identity readyIdentity
  have frame:=output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)
  have addressIdentity:=state_program_identity_of_events_equal _ snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    frame.2.2.2.2 (by rw [frame.2.2.2.1];omega) loopIdentity
  have writtenIdentity:=snapshot.output.trace.program_identity addressIdentity
  exact program_identity_exit p thread snapshot.output.written writtenIdentity

theorem complete_thread_program_identity (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    StateProgramIdentity ((geometry p).threadId thread) (runState p profile thread O steps):=by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.program_identity complete

/-- Identity uniqueness on the actual all-thread graph. Its rf/co/sc relations
remain arbitrary, and no consistency hypothesis is used. -/
theorem observed_program_points_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).uniqueProgramPoints:=by
  apply observed_unique_program_points e
  intro thread
  exact complete_thread_program_identity p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)

#print axioms program_identity_write_result
#print axioms StoreTrace.program_identity
#print axioms program_identity_exit
#print axioms RawExecutionSnapshot.program_identity
#print axioms complete_thread_program_identity
#print axioms observed_program_points_unique
end HopperMatmul
