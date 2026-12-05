import Kernels.HopperMatmul.NoOrdinaryFenceLoopProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem ordinary_fence_free_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (ordinary_fence_free : OrdinaryFenceFreeState state) :
    OrdinaryFenceFreeState (RealMemory.writeResult (geometry p) thread state access) := by
  intro event member origin semantics scope equal
  rw [equal] at member
  have old : (⟨origin,.fence semantics scope⟩:Event SymbolicByte)∈state.events := by
    simpa [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance] using member
  exact ordinary_fence_free _ old origin semantics scope rfl

theorem StoreTrace.ordinary_fence_free {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    OrdinaryFenceFreeState entry → OrdinaryFenceFreeState final := by
  induction trace with
  | empty=>intro ordinary_fence_free;exact ordinary_fence_free
  | write tail bound access valid ih=>intro ordinary_fence_free;exact ordinary_fence_free_write_result p thread _ access (ih ordinary_fence_free)

theorem ordinary_fence_free_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (ordinary_fence_free : OrdinaryFenceFreeState state) :
    OrdinaryFenceFreeState (exitState p thread state) := by
  intro event member origin semantics scope equal
  rw [equal] at member
  have old : (⟨origin,.fence semantics scope⟩:Event SymbolicByte)∈state.events := by
    simpa [exitState,MachineState.advance] using member
  exact ordinary_fence_free _ old origin semantics scope rfl

theorem RawExecutionSnapshot.ordinary_fence_free {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    OrdinaryFenceFreeState snapshot.output.final := by
  have parameterSig:=complete_parameter_ordinary_fence_free p profile thread O steps complete 4 (by decide)
  have entrySig:=ordinary_fence_free_prefill_entry p thread _ parameterSig
  have prefillSig:=ordinary_fence_free_prefill snapshot.entry.prefillData entrySig
  have readySig:=ordinary_fence_free_loop_ready p thread _ prefillSig
  have loopSig:=snapshot.loopTrace.ordinary_fence_free readySig
  have addressSig:=ordinary_fence_free_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopSig
  have writtenSig:=snapshot.output.trace.ordinary_fence_free addressSig
  exact ordinary_fence_free_exit p thread snapshot.output.written writtenSig

theorem complete_thread_ordinary_fence_free (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    OrdinaryFenceFreeState (runState p profile thread O steps) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.ordinary_fence_free complete

#print axioms ordinary_fence_free_write_result
#print axioms StoreTrace.ordinary_fence_free
#print axioms ordinary_fence_free_exit
#print axioms RawExecutionSnapshot.ordinary_fence_free
#print axioms complete_thread_ordinary_fence_free
end HopperMatmul
