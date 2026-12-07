import Kernels.HopperMatmulParam.SourceEventFormsLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_forms_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (source_forms : SourceEventForms state) :
    SourceEventForms (RealMemory.writeResult (geometry p) thread state access) := by
  exact source_forms_emit_memory p thread state _ source_forms (Or.inr rfl)

theorem StoreTrace.source_forms {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    SourceEventForms entry → SourceEventForms final := by
  induction trace with
  | empty=>intro source_forms;exact source_forms
  | write tail bound access valid ih=>intro source_forms;exact source_forms_write_result p thread _ access (ih source_forms)

theorem source_forms_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (source_forms : SourceEventForms state) :
    SourceEventForms (exitState p thread state) := by
  intro event member
  simp [exitState,MachineState.advance] at member
  rcases member with old | rfl
  · exact source_forms event old
  · trivial

theorem RawExecutionSnapshot.source_forms {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    SourceEventForms snapshot.output.final := by
  have fixed:=actual_fixed_entry p profile initial matrixA matrixB pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameterSig : SourceEventForms (runState p profile initial thread O 4):=by
    rw [fixed];exact fixed_entry_source_forms p thread
  have entrySig:=source_forms_prefill_entry p thread _ parameterSig (by rw [fixed]; rfl)
  have prefillSig:=source_forms_prefill snapshot.entry.prefillData entrySig
  have readySig:=source_forms_loop_ready p thread _ prefillSig
  have loopSig:=snapshot.loopTrace.source_forms readySig
  have addressSig:=source_forms_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopSig
  have writtenSig:=snapshot.output.trace.source_forms addressSig
  exact source_forms_exit p thread snapshot.output.written writtenSig

theorem complete_thread_source_forms (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    SourceEventForms (runState p profile initial thread O steps) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.source_forms matrixA matrixB pre complete

#print axioms source_forms_write_result
#print axioms StoreTrace.source_forms
#print axioms source_forms_exit
#print axioms RawExecutionSnapshot.source_forms
#print axioms complete_thread_source_forms
end HopperMatmulParam
