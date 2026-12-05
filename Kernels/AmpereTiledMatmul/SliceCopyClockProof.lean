import Kernels.AmpereTiledMatmul.CopyValueTransportProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_slice_copy_start_instruction (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    (runState p profile thread (e.execution.oracle thread) (77+15*slice)).instruction=78+15*slice := by
  obtain ⟨entry,runEntry,entryPC,entryStatus,entryRegs⟩:=
    consistent_active_loop_entry p profile initial a b pre e consistent complete thread active
  obtain ⟨s,accumulator,hstart,hpc,hs,regs,_⟩:=
    actual_active_history p profile initial e consistent.1 complete w constraints thread 75
      (launchReadParams p) _ _ 0 (fun _=>0) entry runEntry entryPC entryStatus entryRegs slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  have running : (runState p profile thread (e.execution.oracle thread) (75+15*slice)).status=.running:=by
    rw [hstart];exact hs
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) consistent.1.instructions (75+15*slice) running
  change (runState p profile thread (e.execution.oracle thread) (75+15*slice)).instruction=75+15*slice+1 at clock
  rw [hstart] at clock
  have guard:=loop_guard_at_visit p profile thread (e.execution.oracle thread) (75+15*slice)
    (launchReadParams p) _ _ (counterAt 0 slice) accumulator s regs hstart hpc hs
  have time : 75+15*slice+2=77+15*slice:=by omega
  rw [time] at guard
  rw [guard]
  change (loopGuarded s (counterAt 0 slice) p.k).instruction=78+15*slice
  rw [(loop_guard_control s (counterAt 0 slice) p.k).2.2.1,clock]
  omega

#print axioms consistent_slice_copy_start_instruction
end AmpereTiledMatmul.Verification
