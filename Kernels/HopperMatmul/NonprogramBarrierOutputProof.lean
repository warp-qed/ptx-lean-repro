import Kernels.HopperMatmul.NonprogramBarrierLoopProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem nonprogram_barrier_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (signature : NonprogramBarrierState state) :
    NonprogramBarrierState (RealMemory.writeResult (geometry p) thread state access) := by
  intro event member origin record equal nonprogram
  cases origin <;> cases nonprogram
  all_goals
    rw [equal] at member
    have old : event∈state.events := by
      simpa [equal,RealMemory.writeResult,MachineState.emitMemory,MachineState.advance] using member
    exact signature event old _ record equal rfl

theorem StoreTrace.nonprogram_barrier {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    NonprogramBarrierState entry → NonprogramBarrierState final := by
  induction trace with
  | empty=>intro signature;exact signature
  | write tail bound access valid ih=>intro signature;exact nonprogram_barrier_write_result p thread _ access (ih signature)

theorem nonprogram_barrier_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : NonprogramBarrierState state) :
    NonprogramBarrierState (exitState p thread state) := by
  intro event member origin record equal nonprogram
  cases origin <;> cases nonprogram
  all_goals
    rw [equal] at member
    have old : event∈state.events := by
      simpa [equal,exitState,MachineState.advance] using member
    exact signature event old _ record equal rfl

theorem RawExecutionSnapshot.nonprogram_barrier {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    NonprogramBarrierState snapshot.output.final := by
  have parameterSig:=complete_parameter_nonprogram_barrier p profile thread O steps complete 4 (by decide)
  have entrySig:=nonprogram_barrier_prefill_entry p thread _ parameterSig
  have prefillSig:=nonprogram_barrier_prefill snapshot.entry.prefillData entrySig
  have readySig:=nonprogram_barrier_loop_ready p thread _ prefillSig
  have loopSig:=snapshot.loopTrace.nonprogram_barrier readySig
  have addressSig:=nonprogram_barrier_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopSig
  have writtenSig:=snapshot.output.trace.nonprogram_barrier addressSig
  exact nonprogram_barrier_exit p thread snapshot.output.written writtenSig

theorem complete_thread_nonprogram_barrier (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    NonprogramBarrierState (runState p profile thread O steps) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.nonprogram_barrier complete

#print axioms nonprogram_barrier_write_result
#print axioms StoreTrace.nonprogram_barrier
#print axioms nonprogram_barrier_exit
#print axioms RawExecutionSnapshot.nonprogram_barrier
#print axioms complete_thread_nonprogram_barrier
end HopperMatmul
