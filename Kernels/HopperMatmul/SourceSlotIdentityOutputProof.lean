import Kernels.HopperMatmul.SourceSlotIdentityLoopProof
import Common.PTX.ProgramIdentityGraphRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_slot_identity_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte)
    (property : StateSourceSlotIdentity ((geometry p).threadId thread) state) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (RealMemory.writeResult (geometry p) thread state access):=by
  exact MachineState.emit_one_source_slot_identity state (geometry p) thread
    (.memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩)
    property (by intro use bad;cases bad) (by intro record bad;cases bad)

theorem StoreTrace.source_slot_identity {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    StateSourceSlotIdentity ((geometry p).threadId thread) entry →
      StateSourceSlotIdentity ((geometry p).threadId thread) final:=by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>
    intro property
    exact source_slot_identity_write_result p thread _ access (ih property)

theorem source_slot_identity_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateSourceSlotIdentity ((geometry p).threadId thread) state) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (exitState p thread state):=by
  have emitted:=MachineState.emit_one_source_slot_identity state (geometry p) thread .threadExit property (by intro use bad;cases bad) (by intro record bad;cases bad)
  exact state_source_slot_identity_of_events_equal _ ((state.emitKinds (geometry p) thread [.threadExit]).advance) _
    rfl (Nat.le_refl _) emitted

/-- Covers every actual completed source execution, including arbitrary ordinary
Oracle answers, arbitrary successful polling histories, and active refills.
This is identity/provenance evidence only; it asserts no memory-order edges. -/
theorem RawExecutionSnapshot.source_slot_identity {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    StateSourceSlotIdentity ((geometry p).threadId thread) snapshot.output.final:=by
  have parameterIdentity:=complete_parameter_source_slot_identity p profile thread O steps complete 4 (by decide)
  have entryIdentity:=source_slot_identity_prefill_entry p thread _ parameterIdentity
  have prefillIdentity:=source_slot_identity_prefill snapshot.entry.prefillData entryIdentity
  have readyIdentity:=source_slot_identity_loop_ready p thread _ prefillIdentity
  have loopIdentity:=snapshot.loopTrace.source_slot_identity readyIdentity
  have frame:=output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)
  have addressIdentity:=state_source_slot_identity_of_events_equal _ snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    frame.2.2.2.2 (by rw [frame.2.2.2.1];omega) loopIdentity
  have writtenIdentity:=snapshot.output.trace.source_slot_identity addressIdentity
  exact source_slot_identity_exit p thread snapshot.output.written writtenIdentity

theorem complete_thread_source_slot_identity (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    StateSourceSlotIdentity ((geometry p).threadId thread) (runState p profile thread O steps):=by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.source_slot_identity complete

#print axioms source_slot_identity_write_result
#print axioms StoreTrace.source_slot_identity
#print axioms source_slot_identity_exit
#print axioms RawExecutionSnapshot.source_slot_identity
#print axioms complete_thread_source_slot_identity
end HopperMatmul
