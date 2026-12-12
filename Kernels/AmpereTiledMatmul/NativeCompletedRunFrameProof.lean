import Kernels.AmpereTiledMatmul.NativeHistoryReplayFrameProof
import Kernels.AmpereTiledMatmul.NativeOutputEntryRegisterFrameProof
import Kernels.AmpereTiledMatmul.NativeForwardRunFrameProof
import Kernels.AmpereTiledMatmul.WitnessStoreRetProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem actual_loop_exit_replay (p : Params) (c : Witness.ActiveInput p) (profile : MachineProfile)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile c.initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    runState p profile c.thread (e.execution.oracle c.thread) (77+15*(p.k.toNat/16))=
      runNative p profile c.thread larger (e.execution.oracle c.thread) (77+15*(p.k.toNat/16)) := by
  obtain ⟨entry,runEntry,pcEntry,statusEntry,regsEntry,_⟩:=
    actual_active_entry p larger extension profile c.thread (e.execution.oracle c.thread) c.active
  obtain ⟨last,accumulator,runLast,pc,status,regs,_⟩:=
    actual_active_history p larger extension profile c.thread (e.execution.oracle c.thread)
      (e.execution.steps c.thread) 75 (complete c.thread) (launchReadParams p) _ _ 0 (fun _=>0)
      entry runEntry pcEntry statusEntry regsEntry (p.k.toNat/16) (by
        intro earlier before;exact loop_active_before_tiles p.k earlier before)
  have replay:=actual_history_replay p c profile larger extension e complete w constraints
    (p.k.toNat/16) (by rfl)
  have original:=AmpereTiledMatmul.loop_guard_at_visit p profile c.thread (e.execution.oracle c.thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16)) accumulator
    last regs (replay.trans runLast) pc status
  have current:=loop_guard_at_visit p larger profile c.thread (e.execution.oracle c.thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16)) accumulator
    last regs runLast pc status
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  simpa only [time] using original.trans current.symm

/-- Original completion is established from the actual enlarged execution,
not assumed. All stores carry the actual unknown real accumulator values. -/
theorem actual_active_original_exit (p : Params) (c : Witness.ActiveInput p) (profile : MachineProfile)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile c.initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    ∃ finish,(runState p profile c.thread (e.execution.oracle c.thread) finish).status=.exited := by
  obtain ⟨entry,last,runEntry,pc,status,outputRegs,regs⟩:=actual_active_output_entry p profile larger extension
    c.initial c.a c.b c.pre e complete c.thread c.active
  have originalEntry:=(actual_loop_exit_replay p c profile larger extension e complete w constraints).trans runEntry
  let storesEntry:=outputAddressPrefix p c.thread p.n p.c entry 14
  have addressesRun:=AmpereTiledMatmul.actual_output_addresses p profile c.thread (e.execution.oracle c.thread)
    (77+15*(p.k.toNat/16)) p.n p.c entry outputRegs originalEntry pc status 14 (by decide)
  have frame:=output_address_frame p c.thread p.n p.c entry 14 (by decide)
  have storePC : storesEntry.pc=104:=by rw [frame.1,pc]
  have storeStatus : storesEntry.status=.running:=frame.2.1.trans status
  have pointers:=output_address_results p c.thread p.n p.c entry
  have accumulators (i : Fin 4) : storesEntry.registers (49+i.val)=some (.real .f32 (last i)):=
    (output_address_keeps_accumulators p c.thread p.n p.c entry i).trans (regs.accumulators i)
  obtain ⟨runExit,exitStatus⟩:=Witness.actual_stores_ret p profile c (e.execution.oracle c.thread)
    (77+15*(p.k.toNat/16)+14) storesEntry last addressesRun storePC storeStatus
    pointers.1 pointers.2 accumulators
  exact ⟨77+15*(p.k.toNat/16)+14+5,by rw [runExit];exact exitStatus⟩

theorem actual_inactive_original_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (inactive : tileInactive p thread p.m p.n=true) :
    (runState p profile thread O 21).status=.exited := by
  have identity : Source.NativeMemoryExtends (memory p) (memory p):=⟨rfl,rfl,fun _ _ same=>same⟩
  have control:=parameter_control p (memory p) identity profile thread O
  have dispatchRun:=actual_dispatch p (memory p) identity profile thread O
  have runExit:=inactive_actual_exit p (memory p) identity profile thread O p.m p.n _ control.2 inactive dispatchRun
  change (runNative p profile thread (memory p) O 21).status=.exited
  rw [runExit]
  rfl

private theorem run_eq_after_original_exit (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (finish : Nat)
    (exited : (runState p profile thread O finish).status=.exited) :
    ∀ index,runState p profile thread O index=runNative p profile thread larger O index := by
  have prefixRun:=run_of_exited p larger extension thread profile O finish exited
  have finalEq:=prefixRun finish (by rfl)
  have newExit : (runNative p profile thread larger O finish).status=.exited:=by
    change (MachineState.run program (geometry p) thread profile larger O finish).status=.exited
    rw [finalEq];exact exited
  intro index
  by_cases earlier : index≤finish
  · exact (prefixRun index earlier).symm
  · have ordered : finish ≤ index:=by omega
    have oldFrozen:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
      finish (index-finish) exited
    have newFrozen:=MachineState.run_after_exit program (geometry p) thread profile larger O
      finish (index-finish) newExit
    have time : finish+(index-finish)=index:=by omega
    rw [time] at oldFrozen newFrozen
    exact oldFrozen.trans (finalEq.symm.trans newFrozen.symm)

/-- Universal state equality for each actual completed enlarged candidate
under its SAME unified constraint witness. This is deliberately conditional
on that actual protocol evidence, rather than an invalid any-Oracle equality.
The original Pre, actual async semantics and complete states stay unchanged. -/
theorem completed_consistent_run_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    ∀ index,runState p profile thread (e.execution.oracle thread) index=
      runNative p profile thread larger (e.execution.oracle thread) index := by
  have originalExit : ∃ finish,(runState p profile thread (e.execution.oracle thread) finish).status=.exited:=by
    cases active : tileInactive p thread p.m p.n with
    | true=>exact ⟨21,actual_inactive_original_exit p profile thread (e.execution.oracle thread) active⟩
    | false=>
      let context : Witness.ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
      exact actual_active_original_exit p context profile larger extension e complete w constraints
  obtain ⟨finish,exitStatus⟩:=originalExit
  exact run_eq_after_original_exit p larger extension profile thread (e.execution.oracle thread) finish exitStatus

#print axioms actual_loop_exit_replay
#print axioms actual_active_original_exit
#print axioms completed_consistent_run_eq
end AmpereTiledMatmul.NativeFrame
