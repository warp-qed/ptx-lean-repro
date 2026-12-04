import Kernels.HopperMatmul.ProgramMBarrierShapeLoopProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem barrier_shape_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (signature : ProgramBarrierShapeState p thread state) :
    ProgramBarrierShapeState p thread (RealMemory.writeResult (geometry p) thread state access) := by
  intro event member point record equal
  rw [equal] at member
  have old : (⟨.program point,.mbarrier record⟩:Event SymbolicByte)∈state.events := by
    simpa [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance] using member
  exact signature _ old point record rfl

theorem StoreTrace.barrier_shape {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    ProgramBarrierShapeState p thread entry → ProgramBarrierShapeState p thread final := by
  induction trace with
  | empty=>intro signature;exact signature
  | write tail bound access valid ih=>intro signature;exact barrier_shape_write_result p thread _ access (ih signature)

theorem barrier_shape_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : ProgramBarrierShapeState p thread state) :
    ProgramBarrierShapeState p thread (exitState p thread state) := by
  intro event member point record equal
  rw [equal] at member
  have old : (⟨.program point,.mbarrier record⟩:Event SymbolicByte)∈state.events := by
    simpa [exitState,MachineState.advance] using member
  exact signature _ old point record rfl

theorem RawExecutionSnapshot.barrier_shape {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    ProgramBarrierShapeState p thread snapshot.output.final := by
  have parameterSig:=complete_parameter_barrier_shape p profile thread O steps complete 4 (by decide)
  have parameterClock : (runState p profile thread O 4).instruction=5 :=
    (complete_parameter_prefix p profile thread O steps complete 4 (by decide)).2.2.2.1
  have entrySig:=barrier_shape_prefill_entry p thread _ parameterSig parameterClock
  have prefillSig:=barrier_shape_prefill snapshot.entry.prefillData entrySig
  have readySig:=barrier_shape_loop_ready p thread _ prefillSig
  have loopSig:=snapshot.loopTrace.barrier_shape rfl readySig
  have addressSig:=control_property_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopSig
  have writtenSig:=snapshot.output.trace.barrier_shape addressSig
  exact barrier_shape_exit p thread snapshot.output.written writtenSig

theorem complete_thread_barrier_shape (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ProgramBarrierShapeState p thread (runState p profile thread O steps) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.barrier_shape complete

#print axioms barrier_shape_write_result
#print axioms StoreTrace.barrier_shape
#print axioms barrier_shape_exit
#print axioms RawExecutionSnapshot.barrier_shape
#print axioms complete_thread_barrier_shape
end HopperMatmul
