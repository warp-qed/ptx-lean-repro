import Kernels.AmpereTiledMatmul.MatrixReadExecutionProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_actual_slice_matrix_data_reads (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ (published loadA loadB : MachineState)
      (dA : MachineState.LdMatrixData loadAInstruction)
      (dB : MachineState.LdMatrixData loadBInstruction),
      dA.Valid published loadA (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      dB.Valid loadA loadB (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      published.instruction=75+15*slice+8 ∧ loadA.instruction=75+15*slice+9 ∧
      (∀ i,∃ id,(w.graph e).event? id=some (dA.readEvent published (geometry p) thread i) ∧
        (w.graph e).programPoint id=some
          ⟨(geometry p).threadId thread,75+15*slice+8,i.val+1,(dA.order.rank i).val+1⟩ ∧
        (dA.accesses i).footprint.size=2 ∧
        (dA.accesses i).footprint.space=.shared ((geometry p).threadId thread).cta) ∧
      (∀ i,∃ id,(w.graph e).event? id=some (dB.readEvent loadA (geometry p) thread i) ∧
        (w.graph e).programPoint id=some
          ⟨(geometry p).threadId thread,75+15*slice+9,i.val+1,(dB.order.rank i).val+1⟩ ∧
        (dB.accesses i).footprint.size=2 ∧
        (dB.accesses i).footprint.space=.shared ((geometry p).threadId thread).cta) := by
  obtain ⟨s,runStart,pcStart,statusStart,regsStart⟩:=
    consistent_active_loop_entry p profile initial a b pre e consistent complete thread active
  obtain ⟨previous,accumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,_⟩:=
    actual_active_history p profile initial e consistent.1 complete w constraints thread 75
      (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  have reads:=actual_iteration_matrix_data_reads p profile initial e consistent.1 complete w thread
    (75+15*slice) (launchReadParams p) _ _ (counterAt 0 slice) accumulator previous
    runPrevious pcPrevious statusPrevious regsPrevious (loop_active_before_tiles p.k slice before)
  have stillRunning : (runState p profile thread (e.execution.oracle thread) (75+15*slice)).status=.running:=by
    rw [runPrevious]
    exact statusPrevious
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p)
    (e.execution.oracle thread) consistent.1.instructions (75+15*slice) stillRunning
  change (runState p profile thread (e.execution.oracle thread) (75+15*slice)).instruction=75+15*slice+1 at clock
  rw [runPrevious] at clock
  simpa only [clock,Nat.add_assoc] using reads

#print axioms consistent_actual_slice_matrix_data_reads
end AmpereTiledMatmul.Verification
