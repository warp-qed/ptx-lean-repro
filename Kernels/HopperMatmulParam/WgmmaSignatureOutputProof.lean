import Kernels.HopperMatmulParam.WgmmaSignatureLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem signature_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (signature : SignatureState state) :
    SignatureState (RealMemory.writeResult (geometry p) thread state access) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    simpa [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance] using member
  exact signature _ old point n record rfl

theorem StoreTrace.signature {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    SignatureState entry → SignatureState final := by
  induction trace with
  | empty=>intro signature;exact signature
  | write tail bound access valid ih=>intro signature;exact signature_write_result p thread _ access (ih signature)

theorem signature_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (signature : SignatureState state) :
    SignatureState (exitState p thread state) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    simpa [exitState,MachineState.advance] using member
  exact signature _ old point n record rfl

theorem RawExecutionSnapshot.signature {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    SignatureState snapshot.output.final := by
  have fixed:=actual_fixed_entry p profile initial matrixA matrixB pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameterSig : SignatureState (runState p profile initial thread O 4):=by
    rw [fixed];exact fixed_entry_signature p thread
  have entrySig:=signature_prefill_entry p thread _ parameterSig
  have prefillSig:=signature_prefill snapshot.entry.prefillData entrySig
  have readySig:=signature_loop_ready p thread _ prefillSig
  have loopSig:=snapshot.loopTrace.signature readySig
  have addressSig:=signature_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loopSig
  have writtenSig:=snapshot.output.trace.signature addressSig
  exact signature_exit p thread snapshot.output.written writtenSig

theorem complete_thread_signature (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    SignatureState (runState p profile initial thread O steps) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.signature matrixA matrixB pre complete

#print axioms signature_write_result
#print axioms StoreTrace.signature
#print axioms signature_exit
#print axioms RawExecutionSnapshot.signature
#print axioms complete_thread_signature
end HopperMatmulParam
