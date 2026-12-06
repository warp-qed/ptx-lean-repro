import Kernels.HopperMatmulParam.LoopResultRegistersProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def exitState (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  { s.advance with
    status := .exited
    events :=s.events++[⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,.threadExit⟩]}

theorem exit_source : program[67]?=some ⟨none,.scalar .exit⟩ := rfl

structure OutputSnapshot (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (tid : BitVec 32) (base : BitVec 64) (values : Fin 4 → ℝ) (entry : MachineState) where
  written : MachineState
  trace : StoreTrace p initial thread (base+outputOffset tid) values (outputPrefix tid base entry 9) 4 written

def OutputSnapshot.final {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {tid : BitVec 32} {base : BitVec 64} {values : Fin 4 → ℝ} {entry : MachineState}
    (snapshot : OutputSnapshot p initial thread tid base values entry) : MachineState :=
  exitState p thread snapshot.written

/-- The actual nine address instructions, four typed writes and ret, and the
result at the candidate's supplied completion index. No matrix Post assumed. -/
theorem complete_output (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (s : MachineState) (tid : BitVec 32) (base : BitVec 64) (values : Fin 4 → ℝ)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=54) (running : s.status=.running)
    (ht : s.registers 5=some (.bits 32 tid)) (hb : s.registers 22=some (.bits 64 base))
    (hv : ∀ element,s.registers (30+element.val)=some (.real .f32 (values element))) :
    ∃ snapshot : OutputSnapshot p initial thread tid base values s,
      runState p profile initial thread O (index+9)=outputPrefix tid base s 9 ∧
      runState p profile initial thread O (index+13)=snapshot.written ∧
      runState p profile initial thread O (index+14)=snapshot.final ∧
      runState p profile initial thread O steps=snapshot.final := by
  have addressRun:=run_output_address p initial profile thread O tid base s index pc running ht hb reached 9 (by decide)
  have addressFrame:=output_frame tid base s 9 (by decide)
  have addressPC : (outputPrefix tid base s 9).pc=63 := by rw [addressFrame.1,pc]
  have addressRunning : (outputPrefix tid base s 9).status=.running := addressFrame.2.1.trans running
  have addressValues : ∀ element,(outputPrefix tid base s 9).registers (30+element.val)=
      some (.real .f32 (values element)) := fun element=>
    (output_preserves_accumulators tid base s element).trans (hv element)
  obtain ⟨written,writtenRun,trace⟩:=
    complete_output_writes p initial profile thread O steps (index+9) complete (outputPrefix tid base s 9)
      (base+outputOffset tid) values addressRun addressPC addressRunning
      (output_pointer_register tid base s) addressValues 4 (by decide)
  change runState p profile initial thread O (index+13)=written at writtenRun
  have writeFrame:=trace.frame
  have writtenPC : written.pc=67 := by rw [writeFrame.1,addressPC]
  have writtenRunning : written.status=.running := writeFrame.2.1.trans addressRunning
  have exitRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+13)
    written (exitState p thread written) (.scalar .exit) writtenRun writtenRunning
    (by rw [writtenPC];exact exit_source) rfl
  change runState p profile initial thread O (index+14)=exitState p thread written at exitRun
  have hr : (runState p profile initial thread O (index+13)).status=.running := by
    rw [writtenRun];exact writtenRunning
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p initial)
    O steps (index+13) complete hr
  have frozen:=MachineState.run_after_exit program (geometry p) thread profile (memory p initial) O
    (index+14) (steps-(index+14)) (by change (runState p profile initial thread O (index+14)).status=.exited;rw [exitRun];rfl)
  have sum : index+14+(steps-(index+14))=steps := by omega
  rw [sum] at frozen
  change runState p profile initial thread O steps=runState p profile initial thread O (index+14) at frozen
  rw [exitRun] at frozen
  exact ⟨⟨written,trace⟩,addressRun,writtenRun,exitRun,frozen⟩

#print axioms exit_source
#print axioms complete_output
end HopperMatmulParam
