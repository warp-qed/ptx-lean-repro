import Kernels.HopperMatmulParam.ProgramMBarrierShapeLoopProof
namespace HopperMatmulParam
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

theorem StoreTrace.barrier_shape {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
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

theorem RawExecutionSnapshot.barrier_shape {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ProgramBarrierShapeState p thread snapshot.output.final := by
  have fixed:=actual_fixed_entry p profile initial matrixA matrixB pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameterSig : ProgramBarrierShapeState p thread (runState p profile initial thread O 4):=by
    rw [fixed];exact fixed_entry_barrier_shape p thread
  have parameterClock : (runState p profile initial thread O 4).instruction=5:=by rw [fixed];rfl
  have entrySig:=barrier_shape_prefill_entry p thread _ parameterSig parameterClock
  have prefillSig:=barrier_shape_prefill snapshot.entry.prefillData entrySig
  have readySig:=barrier_shape_loop_ready p thread _ prefillSig
  have loopSig:=snapshot.loopTrace.barrier_shape rfl readySig
  have addressSig:=control_property_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopSig
  have writtenSig:=snapshot.output.trace.barrier_shape addressSig
  exact barrier_shape_exit p thread snapshot.output.written writtenSig

theorem complete_thread_barrier_shape (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ProgramBarrierShapeState p thread (runState p profile initial thread O steps) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.barrier_shape matrixA matrixB pre complete

#print axioms barrier_shape_write_result
#print axioms StoreTrace.barrier_shape
#print axioms barrier_shape_exit
#print axioms RawExecutionSnapshot.barrier_shape
#print axioms complete_thread_barrier_shape
end HopperMatmulParam
