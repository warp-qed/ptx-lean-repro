import Kernels.AmpereTiledMatmul.NativeGlobalWriteLoopFrameProof
import Kernels.AmpereTiledMatmul.NativeOutputEntryRegisterFrameProof
import Kernels.AmpereTiledMatmul.WitnessStoreRetProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Actual full output trace with its actual unknown accumulator. Reusing
the original positive store evaluator does not select a chosen Oracle or
assume the matrix-product value. The actual enlarged graph stays unchanged. -/
theorem actual_output_source_trace (p : Params) (c : Witness.ActiveInput p) (profile : MachineProfile)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile c.initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    ∃ (entry : MachineState) (last : Fin 4 → ℝ),
      NoGlobalWrites p entry ∧
      (∀ count,count≤4 → runNative p profile c.thread larger (e.execution.oracle c.thread)
        (91+15*(p.k.toNat/16)+count)=Witness.stores p c last entry count) ∧
      e.execution.finalState c.thread=exitResult p c.thread (Witness.stores p c last entry 4) := by
  obtain ⟨output,last,runOutput,pc,status,outputRegs,regs⟩:=actual_active_output_entry p profile larger extension
    c.initial c.a c.b c.pre e complete c.thread c.active
  have originalOutput:=(actual_loop_exit_replay p c profile larger extension e complete w constraints).trans runOutput
  let entry:=outputAddressPrefix p c.thread p.n p.c output 14
  have oldRun:=AmpereTiledMatmul.actual_output_addresses p profile c.thread (e.execution.oracle c.thread)
    (77+15*(p.k.toNat/16)) p.n p.c output outputRegs originalOutput pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at oldRun
  have newRun : runNative p profile c.thread larger (e.execution.oracle c.thread) (91+15*(p.k.toNat/16))=entry:=
    (completed_consistent_run_eq p profile c.initial c.a c.b c.pre larger extension e complete w constraints
      c.thread (91+15*(p.k.toNat/16))).symm.trans oldRun
  have frame:=output_address_frame p c.thread p.n p.c output 14 (by decide)
  have pcEntry : entry.pc=104:=by rw [frame.1,pc]
  have statusEntry : entry.status=.running:=frame.2.1.trans status
  have pointers:=output_address_results p c.thread p.n p.c output
  have accumulators (j : Fin 4) : entry.registers (49+j.val)=some (.real .f32 (last j)):=
    (output_address_keeps_accumulators p c.thread p.n p.c output j).trans (regs.accumulators j)
  have oldStores:=Witness.actual_stores p profile c (e.execution.oracle c.thread) (91+15*(p.k.toNat/16))
    entry last oldRun pcEntry statusEntry pointers.1 pointers.2 accumulators
  have oldExit:=Witness.actual_stores_ret p profile c (e.execution.oracle c.thread) (91+15*(p.k.toNat/16))
    entry last oldRun pcEntry statusEntry pointers.1 pointers.2 accumulators
  have newExit : runNative p profile c.thread larger (e.execution.oracle c.thread) (91+15*(p.k.toNat/16)+5)=
      exitResult p c.thread (Witness.stores p c last entry 4):=
    (completed_consistent_run_eq p profile c.initial c.a c.b c.pre larger extension e complete w constraints
      c.thread (91+15*(p.k.toNat/16)+5)).symm.trans oldExit.1
  have exitStatus : (runNative p profile c.thread larger (e.execution.oracle c.thread)
      (91+15*(p.k.toNat/16)+5)).status=.exited:=by rw [newExit];rfl
  have noWrites : NoGlobalWrites p output:=by
    have none:=active_output_entry_no_global_writes p profile c.initial c.a c.b c.pre larger extension
      e complete w constraints c.thread c.active
    rw [runOutput] at none
    exact none
  refine ⟨entry,last,no_global_writes_of_events_eq p output entry noWrites frame.2.2.2.2,?_,?_⟩
  · intro count bound
    exact (completed_consistent_run_eq p profile c.initial c.a c.b c.pre larger extension e complete w constraints
      c.thread (91+15*(p.k.toNat/16)+count)).symm.trans (oldStores count bound)
  · change runNative p profile c.thread larger (e.execution.oracle c.thread) (e.execution.steps c.thread)=_
    rw [exited_states_equal p larger profile c.thread (e.execution.oracle c.thread) (e.execution.steps c.thread)
      (91+15*(p.k.toNat/16)+5) (complete c.thread) exitStatus,newExit]

theorem stored_event_cases (p : Params) (c : Witness.ActiveInput p) (last : Fin 4 → ℝ)
    (entry : MachineState) :
    ∀ count,count≤4 → ∀ event,event∈(Witness.stores p c last entry count).events →
      event∈entry.events ∨ ∃ j : Fin 4,j.val<count ∧ event=
        ⟨.program ⟨(geometry p).threadId c.thread,entry.instruction+j.val,0,0⟩,
          .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
            none,some (Witness.outputAccess p c last j)⟩⟩ := by
  intro count
  induction count with
  | zero=>intro _ event member;exact Or.inl member
  | succ count ih=>
    intro bound event member
    have below : count<4:=by omega
    let j : Fin 4:=⟨count,below⟩
    simp only [Witness.stores,below,reduceDIte] at member
    change event∈(Witness.stores p c last entry count).events++[_] at member
    rcases List.mem_append.mp member with earlier | fresh
    · rcases ih (by omega) event earlier with old | ⟨i,before,same⟩
      · exact Or.inl old
      · exact Or.inr ⟨i,by omega,same⟩
    · simp only [List.mem_singleton] at fresh
      subst event
      have clock:=(Witness.stores_frame p c last entry count (by omega)).2.2.2.2
      exact Or.inr ⟨j,by dsimp only [j];omega,by rw [clock]⟩

theorem active_global_store_case (p : Params) (c : Witness.ActiveInput p) (profile : MachineProfile)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile c.initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈e.execution.threadEvents c.thread) (selected : event.memory?=some operation)
    (written : operation.write=some access) (global : access.footprint.space=.global p.launch.device) :
    ∃ (entry : MachineState) (last : Fin 4 → ℝ) (j : Fin 4),
      runNative p profile c.thread larger (e.execution.oracle c.thread) (91+15*(p.k.toNat/16))=entry ∧
      event=⟨.program ⟨(geometry p).threadId c.thread,entry.instruction+j.val,0,0⟩,
        .memory ⟨.gpuThread ((geometry p).threadId c.thread),.store,⟨.weak,none,.generic⟩,
          none,some (Witness.outputAccess p c last j)⟩⟩ ∧ access=Witness.outputAccess p c last j ∧
      e.execution.finalState c.thread=exitResult p c.thread (Witness.stores p c last entry 4) := by
  obtain ⟨entry,last,none,runs,final⟩:=actual_output_source_trace p c profile larger extension e complete w constraints
  change event∈(e.execution.finalState c.thread).events at member
  rw [final] at member
  change event∈(Witness.stores p c last entry 4).events++[_] at member
  rcases List.mem_append.mp member with store | exit
  · rcases stored_event_cases p c last entry 4 (by decide) event store with old | ⟨j,_,same⟩
    · exact False.elim (none event operation access old selected written global)
    · refine ⟨entry,last,j,by simpa only [Nat.add_zero,Witness.stores] using runs 0 (by decide),same,?_,final⟩
      subst event
      cases selected
      exact Option.some.inj written.symm
  · simp only [List.mem_singleton] at exit
    subst event;cases selected

#print axioms actual_output_source_trace
#print axioms active_global_store_case
end AmpereTiledMatmul.NativeFrame
